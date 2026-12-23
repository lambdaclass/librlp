#!/usr/bin/env bash
# Writes the generated part of a release candidate's notes to standard output.
#
#   release-notes.sh vX.Y.Z-rc.N [vPREVIOUS]
#
# It reads the commits from the checkout, so it runs the same on a laptop. RELEASE.md says how
# these notes become the final ones.
set -euo pipefail

tag="$1"
previous="${2:-}"
repo_url="https://github.com/${GITHUB_REPOSITORY:-lambdaclass/librlp}"
version="${tag#v}"        # X.Y.Z-rc.N
final="v${version%%-*}"   # vX.Y.Z

# The last release is on its own branch, so count from where this history leaves it.
range="HEAD"
since=""
if [ -n "$previous" ]; then
  range="$(git merge-base HEAD "$previous")..HEAD"
  since=" since \`${previous}\`"
fi

# One line per commit. A subject is plain text: it must not mention anybody or open a tag.
list() {
  git log --no-merges --format="- [\`%h\`](${repo_url}/commit/%H) - %s *(%an)*" "$range" \
    | sed -e 's/&/\&amp;/g' -e 's/</\&lt;/g' -e 's/@/@<!-- -->/g'
}

# section <title> <subjects to keep>: a commit without a type goes to the last section.
section() {
  local commits
  commits="$(list | grep -E -- "$2" || true)"
  if [ -n "$commits" ]; then
    printf '### %s\n\n%s\n\n' "$1" "$commits"
  fi
}
typed() { printf '\\) - (%s)(\\([^)]*\\))?!?: ' "$1"; }

cat <<NOTES
> [!NOTE]
> **Release Candidate for \`${final}\`.** It becomes the final release once promoted. See [RELEASE.md](${repo_url}/blob/main/RELEASE.md).

## Quick Upgrade

A candidate is not on crates.io, so take it from its tag:

\`\`\`toml
[dependencies]
librlp = { git = "${repo_url}", tag = "${tag}", features = ["librlp-derive"] }
\`\`\`

## Crates & Verification

| Crate | Artifact | Checksum | Provenance |
|---|---|---|---|
| \`librlp\` | [\`librlp-${final#v}.crate\`](${repo_url}/releases/download/${tag}/librlp-${final#v}.crate) | [\`SHA256SUMS\`](${repo_url}/releases/download/${tag}/SHA256SUMS) | GitHub Attestation |
| \`librlp-derive\` | [\`librlp-derive-${final#v}.crate\`](${repo_url}/releases/download/${tag}/librlp-derive-${final#v}.crate) | [\`SHA256SUMS\`](${repo_url}/releases/download/${tag}/SHA256SUMS) | GitHub Attestation |

<details>
<summary>Verify the crates (SHA-256 and build provenance)</summary>

\`\`\`bash
gh release download ${tag} --repo ${repo_url#https://github.com/}
sha256sum -c SHA256SUMS   # on macOS: shasum -a 256 -c SHA256SUMS
gh attestation verify librlp-${final#v}.crate --repo ${repo_url#https://github.com/}
gh attestation verify librlp-derive-${final#v}.crate --repo ${repo_url#https://github.com/}
\`\`\`

crates.io serves these same files: the \`cksum\` of each version in its index is the checksum above. \`Cargo.lock\` holds the dependency versions that the crates were built and packaged with.

</details>

## Full Changelog & Contributors

<details>
<summary>All commits${since} ($(git rev-list --no-merges --count "$range") commits, $(git log --no-merges --format=%an "$range" | sort -u | wc -l | tr -d ' ') contributors)</summary>

NOTES

all_types='feat|fix|perf|refactor|revert|docs|test|ci|build|chore|style'
section "New Features" "$(typed feat)"
section "Bug Fixes" "$(typed fix)"
section "Performance" "$(typed perf)"
section "Refactoring" "$(typed 'refactor|revert')"
section "Documentation, Tests & CI" "$(typed 'docs|test|ci|build|chore|style')"
others="$(list | grep -v -E -- "$(typed "$all_types")" || true)"
if [ -n "$others" ]; then
  printf '### Other Changes\n\n%s\n\n' "$others"
fi

printf '</details>\n\n'
if [ -n "$previous" ]; then
  printf '**Full Changelog:** %s/compare/%s...%s\n' "$repo_url" "$previous" "$tag"
else
  printf '**Full Changelog:** %s/commits/%s\n' "$repo_url" "$tag"
fi
