"""Supplementary OpenAI modules at the V87 pin, with proof-only compatibility edits."""

from hashlib import sha256
import urllib.error
import urllib.request

BOOKS = (
    (
        "a5954693027ba9fe7d0419c87618cafaaeaf83721fce8975d7bb2d95e34ed80e",
        "OAI/NumberTheory/ABC/Basic.lean",
    ),
    (
        "0b3223ddbbdd881f4fbd0d8a05406e10c3e385b3f09521e181f163d36eac465f",
        "OAI/NumberTheory/Transcendence/Shared/Compound.lean",
    ),
    (
        "e213c934b7f90cbb4440c315300e6135ae77437114c395254809a446f31d6860",
        "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean",
    ),
    (
        "29dff2fc2c872dace7904b67da3b401308cf576f15b8000fa2ef850495113ea8",
        "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean",
    ),
    (
        "dc7b6a58a238a27a1bfea02b8f14424b95801274db7ac5bf3e38c8bfa394d5a9",
        "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Wick.lean",
    ),
    (
        "69de6af218066df66d4b10a77511151d9fe3c24a0a6d79cb16302865cb0051b0",
        "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean",
    ),
    (
        "7272bdc965349b9c8cb54e66c9c6d558dc149495fd970e3b86f9fee66b0c38c9",
        "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean",
    ),
    (
        "e068ae38a188a4076d244bdb0f87bdf87ef7c2ed29508a7c947bcb15595b390b",
        "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean",
    ),
)

# Each replacement must occur exactly once. Check compiled source bytes too.
EDITS = {
    "OAI/NumberTheory/Transcendence/Shared/Compound.lean": (
        "c19e0aa234a096ed5443678163b84e1445b63576917e3c4e32130ec616e7dcfc",
        (
            (
                "[det_apply', mul_apply, Fintype.prod_sum",
                "[det_apply', Matrix.mul_apply, Fintype.prod_sum",
            ),
        ),
    ),
    "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean": (
        "9c0db07179a5cd2f29707ed0cccf639f834b88a8e854937ed5b69b2195fec3d2",
        (
            (
                "fun p hp ↦ h p.1 hp.1 p.2 hp.2",
                "fun (p : E × E) (hp : p ∈ S ×ˢ S) ↦ h p.1 hp.1 p.2 hp.2",
            ),
        ),
    ),
    "OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean": (
        "72e13a22937e91138dc2bc9853aa2b0646746b2089b8b80d8e2561820e361452",
        (
            (
                "[approxPoly, Polynomial.coeff_monomial, hn]",
                "[approxPoly, Polynomial.coeff_monomial, Finsupp.single_apply, hn]",
            ),
        ),
    ),
}


def get_books(folder, checkout, commit):
    for digest, path in BOOKS:
        if checkout is None:
            url = f"https://raw.githubusercontent.com/openai/math/{commit}/lean/{path}"
            for attempt in range(3):
                try:
                    with urllib.request.urlopen(url, timeout=60) as response:
                        data = response.read()
                    break
                except (urllib.error.URLError, TimeoutError):
                    if attempt == 2:
                        raise
        else:
            data = (checkout / "lean" / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise RuntimeError(f"OpenAI source mismatch in {path}")
        if path in EDITS:
            port_digest, edits = EDITS[path]
            for a, b in edits:
                if data.count(a.encode()) != 1:
                    raise RuntimeError(f"Replacement context changed in {path}")
                data = data.replace(a.encode(), b.encode())
            if sha256(data).hexdigest() != port_digest:
                raise RuntimeError(f"Adapted source mismatch in {path}")
        target = folder / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
