use crate::{Header, RlpBuf, RlpDecode, RlpEncode, RlpError};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

impl RlpEncode for Ipv4Addr {
    fn encode(&self, buf: &mut RlpBuf) {
        self.octets().encode(buf);
    }

    fn encoded_length(&self) -> usize {
        self.octets().encoded_length()
    }
}

impl RlpDecode for Ipv4Addr {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let octets: [u8; 4] = RlpDecode::decode(buf)?;
        Ok(Ipv4Addr::from(octets))
    }
}

impl RlpEncode for Ipv6Addr {
    fn encode(&self, buf: &mut RlpBuf) {
        self.octets().encode(buf);
    }

    fn encoded_length(&self) -> usize {
        self.octets().encoded_length()
    }
}

impl RlpDecode for Ipv6Addr {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        let octets: [u8; 16] = RlpDecode::decode(buf)?;
        Ok(Ipv6Addr::from(octets))
    }
}

impl RlpEncode for IpAddr {
    fn encode(&self, buf: &mut RlpBuf) {
        match self {
            IpAddr::V4(addr) => addr.encode(buf),
            IpAddr::V6(addr) => addr.encode(buf),
        }
    }

    fn encoded_length(&self) -> usize {
        match self {
            IpAddr::V4(addr) => addr.encoded_length(),
            IpAddr::V6(addr) => addr.encoded_length(),
        }
    }
}

impl RlpDecode for IpAddr {
    fn decode(buf: &mut &[u8]) -> Result<Self, RlpError> {
        // Peek at the header to determine the payload length without consuming
        let mut peek = *buf;
        let header = Header::decode(&mut peek)?;
        if header.list {
            return Err(RlpError::UnexpectedList);
        }
        match header.payload_length {
            4 => {
                let octets: [u8; 4] = RlpDecode::decode(buf)?;
                Ok(IpAddr::V4(Ipv4Addr::from(octets)))
            }
            16 => {
                let octets: [u8; 16] = RlpDecode::decode(buf)?;
                Ok(IpAddr::V6(Ipv6Addr::from(octets)))
            }
            _ => Err(RlpError::Custom("invalid IP address length".into())),
        }
    }
}
