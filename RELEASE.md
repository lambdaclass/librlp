# Releasing librlp

`librlp` and `librlp-derive` are released together, with one version. A release is cut as a
**candidate** (`vX.Y.Z-rc.N`), tested, and then **promoted** to the final version (`vX.Y.Z`).
Promotion does not rebuild anything: crates.io gets the same bytes that were tested.

| Workflow | Trigger | Publishes |
|---|---|---|
| [Release](.github/workflows/release.yml) | push of a `vX.Y.Z-rc.N` tag | a GitHub pre-release with the two `.crate` files, `Cargo.lock`, `SHA256SUMS` and build provenance |
| | manual run, given a `vX.Y.Z-rc.N` tag | nothing: it shows the notes and keeps the assets as a workflow artifact |
| [Publish crates](.github/workflows/publish.yml) | a pre-release promoted to a release | `librlp-derive`, then `librlp`, to crates.io |
| | manual run, given a `vX.Y.Z` tag | nothing by default; with `dry_run` off, whichever crates are still missing |

A version on crates.io can never be replaced, only yanked. So Publish crates stops before the
upload unless all of these hold:

- The tag is `vX.Y.Z`, and its release is neither a draft nor a pre-release.
- The assets match `SHA256SUMS`, and their provenance names this repository's Release workflow
  and the commit of the final tag.
- The tag packages to exactly the `.crate` files of the candidate.

## Repository setup

These are needed once, and only a maintainer can create them:

- An environment named `crates-release-prod`, with required reviewers.
- In it, the secret `CRATES_IO_TOKEN`: a crates.io token with the `publish-new` and
  `publish-update` scopes, for the crates `librlp` and `librlp-derive`.

## Cutting a release

### 1. Create the release branch

```sh
git fetch origin
git switch -c release/vX.Y.Z origin/main
```

### 2. Bump the version

In the root `Cargo.toml`, set the version in both places: `X.Y.Z` in `version` under
`[workspace.package]`, and `=X.Y.Z` in the requirement of `librlp-derive` under
`[workspace.dependencies]`. The requirement is exact because the derived code calls internals of
`librlp`. Then check that the crates package, commit, and push the branch. CI runs on it.

```sh
cargo package -p librlp-derive -p librlp
```

While the major version is 0, a breaking change bumps the minor version. A change that rejects
bytes that were accepted before, or that changes what a type encodes to, is breaking.

### 3. Tag a candidate

First rehearse it: **Actions → Release → Run workflow** on `release/vX.Y.Z`, with `rc_tag` set to
`vX.Y.Z-rc.1`. The run summary shows the assets and the notes. Then push the tag:

```sh
git tag vX.Y.Z-rc.1
git push origin vX.Y.Z-rc.1
```

### 4. Test the candidate

- [ ] CI passes on the commit of the tag.
- [ ] The checksums and the provenance verify, with the commands in the notes.
- [ ] A project that depends on librlp builds and passes its tests with the candidate's tag:
      `librlp = { git = "https://github.com/lambdaclass/librlp", tag = "vX.Y.Z-rc.1" }`.
- [ ] The benchmarks against the previous release show no unexplained regression.

If it needs a fix, commit it to `release/vX.Y.Z`, push, and tag the next candidate. The final tag
must point at the commit that was tested.

### 5. Promote the candidate

On the [releases page](https://github.com/lambdaclass/librlp/releases), click **Edit** on the
tested pre-release. In **one** edit:

1. Change the tag to `vX.Y.Z`, with **Create new tag on publish**, and set its **Target** to
   `release/vX.Y.Z`.
2. Change the title to `librlp vX.Y.Z`.
3. Turn the generated notes into the final ones, as [below](#release-notes).
4. Untick **Set as a pre-release** and tick **Set as the latest release**.
5. Click **Update release**.

This creates the tag and starts Publish crates. If the branch has moved past the candidate, the
workflow stops, because the provenance names another commit: see
[Troubleshooting](#troubleshooting).

### 6. Check what was published

```sh
cargo info librlp@X.Y.Z
cargo info librlp-derive@X.Y.Z
```

### 7. Merge the release branch back into `main`

Open a pull request from `release/vX.Y.Z` into `main`. Until it is merged, `main` has the previous
version and misses any fix made for a later candidate.

## Release notes

The notes have nine blocks, in the order that a reader needs them: whether to upgrade, then how,
then what changed. CI generates the ones marked *generated*. Write the others when promoting.

| # | Block | Source |
|---|---|---|
| 1 | Executive summary, with no heading. For a candidate, the banner | curated |
| 2 | `## Upgrade Priority` | curated |
| 3 | `## Before You Upgrade` | curated |
| 4 | `## Highlights` | curated |
| 5 | `## Quick Upgrade` | generated |
| 6 | `## Crates & Verification` | generated |
| 7 | `## What Changed` | curated |
| 8 | `## Ecosystem Compatibility & Known Limitations` | curated |
| 9 | `## Full Changelog & Contributors` | generated |

In the generated blocks:

- Remove the Release Candidate banner.
- Replace every `vX.Y.Z-rc.N` with `vX.Y.Z`: the assets move to the URLs of the new tag.
- In Quick Upgrade, replace the text and the `git` dependency with
  `librlp = { version = "X.Y.Z", features = ["librlp-derive"] }`.

For the curated blocks, start from this template:

```markdown
<What this release changes, in one or two sentences.> <Whether code that uses librlp must change.>

## Upgrade Priority

| Use | Priority | Code changes | Reason |
|---|---|---|---|
| Decoding untrusted input | <Mandatory / Recommended / Optional> | <None / what> | <reason> |
| Encoding only | <priority> | <changes> | <reason> |
| `no_std` and zkVM targets | <priority> | <changes> | <reason> |
| Manual `RlpEncode` / `RlpDecode` implementations | <priority> | <changes> | <reason> |

## Before You Upgrade

> [!WARNING]
> **<Input that is now rejected, or an encoding that changed>**
> - **Who is affected:** <types, attributes or features>
> - **Before:** `<bytes or code>`
> - **After:** `<bytes or code>`
> - **Migration:** <exact change>

> [!IMPORTANT]
> **<API that was renamed or removed>**
> - **Before:** `<code>`
> - **After:** `<code>`

## Highlights

- **<Improvement>:** <measured before and after, with the CPU and the benchmark>.

<!-- generated: Quick Upgrade, Crates & Verification -->

## What Changed

### Decoding
- <Behavior that a user can observe.> (#PR)

### Encoding
### Lazy Decoding
### Derive Macros
### Type Support
### Security & Soundness

## Ecosystem Compatibility & Known Limitations

- **Rust:** <oldest version tested>.
- **Integrations:** <versions of alloy-primitives, ruint and ethereum-types tested>.
- **Known limitations:** <limitation and workaround>.

<!-- generated: Full Changelog & Contributors -->
```

Say in one line that nothing needs to change when there is no alert to show, and drop the domains
of What Changed with no entries. Take every number from a measurement of this release.

## Troubleshooting

**Publish crates did not start.** It starts on the edit that unticks **Set as a pre-release**. Run
it by hand: **Actions → Publish crates → Run workflow**, with the final tag and `dry_run` off.

**The provenance or the crates do not match.** The final tag is not on the candidate's commit.
Nothing was published. Compare the two, and move the final tag to the tested commit:

```sh
git ls-remote origin 'refs/tags/vX.Y.Z*'
```

**`librlp-derive` was published and `librlp` was not.** Fix the cause and run the workflow again. It
skips a crate that is already there, after checking its checksum.

**A published version is wrong.** Yank it, which stops new projects from selecting it and breaks no
existing one. Then release a fix with a new version.

```sh
cargo yank --version X.Y.Z librlp
```
