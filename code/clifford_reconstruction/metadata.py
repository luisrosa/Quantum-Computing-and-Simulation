"""Lossless JSON metadata for integer fields of M3 certificates.

Widths and work counters usually fit comfortably in JSON integers. A very
large raw frequency can survive in the metadata of even a constant answer.
Keep small integers unchanged and use a tagged hexadecimal string above
2048 bits, the same cutoff used for the rational entries.
"""

def _map_fields(value, scalar):
    if isinstance(value, dict):
        return {k: _map_fields(v, scalar) for k, v in value.items()}
    if isinstance(value, list):
        return [_map_fields(v, scalar) for v in value]
    return scalar(value)


def encode_metadata(value):
    def encode(x):
        if isinstance(x, int) and x.bit_length() > 2048:
            return f"ihex1:{x:x}"
        return x
    return _map_fields(value, encode)


def decode_metadata(value):
    """Decode tagged integer fields after json.loads. Rational strings stay encoded."""
    def decode(x):
        if isinstance(x, str) and x.startswith("ihex1:"):
            return int(x[6:], 16)
        return x
    return _map_fields(value, decode)
