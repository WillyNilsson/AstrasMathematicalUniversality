#!/usr/bin/env python3
"""Replay V87 against pinned upstream declarations, outside Astra's Lake project."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import urllib.request
import urllib.error

from patch import apply as port

HERE = Path(__file__).resolve().parent
ABC = "6b1a33c1a32933e35fb9584b09ac00f74f4eea16"
MATH = "25d68c071b4859f800ddbe07a3d51f37830104d2"
# Topological order, with paths relative to openai/math/lean.
OPENAI = (
    (
        "c8e32b29b4089e58cc30ee5cca4f78177fa10c107f94071e1fbd778932d9c0ed",
        "OAI/NumberTheory/Transcendence/Schanuel/StateSpace/Alphabet.lean",
    ),
    (
        "71140008f042712479ad97ed58ff9d745528bc337c0a809b2935493cd64c8c3a",
        "OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Alphabet.lean",
    ),
    (
        "3af293b9a15bd7f8170c7cda61d46917931786d3a0ec21307fb21f9a4fca51b7",
        "OAI/NumberTheory/Transcendence/MixedTate/Interpolation/Law.lean",
    ),
    (
        "6bbaeb42389252ed3b5b2f91ecc56d5db87b47412ef2ca79fa98e18ab7a5bea4",
        "OAI/NumberTheory/Transcendence/Entropic/P/Defs.lean",
    ),
    (
        "be664f5f47294c863bed079a6a033139a07117428958e6e9c876b1ad5939298b",
        "OAI/NumberTheory/Transcendence/Schanuel/StateSpace/Entropy.lean",
    ),
    (
        "f5dac7c0f6672377799843bc2fd84f0307105fc90bb250042c7466cb5e4dc184",
        "OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Shannon.lean",
    ),
    (
        "d4358fa285e6f55138a6655aa6a4e7d4759b316d30dddd3c614a8ee78a5626b7",
        "OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Refinements.lean",
    ),
    (
        "d8d11155f7416ae6f78386c7c0c46d2c44286d3a01ad3ca319874b3d32f74f9b",
        "OAI/NumberTheory/Transcendence/Schanuel/Circuit/Basic.lean",
    ),
    (
        "529359460e30c802c0ad12c359e7df281263a9d264fd5b87468d307f9ac7ed1e",
        "OAI/NumberTheory/Transcendence/Schanuel/Circuit/Metric.lean",
    ),
    (
        "c5e1668ffccb640a4ac413d5b5f278389fae07002d79d0ac1613aec6cb484043",
        "OAI/NumberTheory/Transcendence/Schanuel/CAT/Basic.lean",
    ),
    (
        "d93c1757db4786a7b03afce8194cc7143677eac3b479d606b9dc989f9ead2b58",
        "OAI/NumberTheory/Transcendence/Schanuel/CAT/Rays.lean",
    ),
    (
        "7be96f6c82ebb5c4f204fa576ab7161f2f6a642e8671f38f31863b785818a14f",
        "OAI/NumberTheory/Transcendence/Schanuel/Circuit/Geodesic.lean",
    ),
    (
        "59c72572b43f35c2165105d0553a90139ac498661fa686ed5f9ca820cbe2cd3a",
        "OAI/Analysis/Harmonic/CircleMeasure.lean",
    ),
    (
        "717008690ed9f19c6e97d456e6e600ba04b90c01f42fde5f98deaf0064bfd219",
        "OAI/NumberTheory/Transcendence/Schanuel/CAT/Interpolation.lean",
    ),
    (
        "fe3ec1d1158d0bdda50d7561a674e9f870cf506b56384b472ff232c9b5e3a200",
        "OAI/NumberTheory/Transcendence/Schanuel/Circuit/Interpolation.lean",
    ),
    (
        "293eecfb34075786692d96c9309e675db025f65f3f62fa5253bf85ef3353ee19",
        "OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Base.lean",
    ),
    (
        "15aaef0d86bd8c4b4bc4cd688c471c339c8905bac5c16ba59f9dec09f2eaee68",
        "OAI/NumberTheory/Transcendence/Schanuel/StateSpace/Chart.lean",
    ),
    (
        "c53e088a436779ffb8379abdf76ebd0520f52e710afd9d526289685de2bf15ae",
        "OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Chart.lean",
    ),
    (
        "67a897e15127442f2614a60cec5aadd8413878e41f7b8084abe08fe522a2e867",
        "OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Calculus.lean",
    ),
    (
        "3777a40bcaff47de1d51ee2f84f0d8f1501206d438068f37f1ebdef07977c461",
        "OAI/NumberTheory/Transcendence/Schanuel/CAT/PointedLimit.lean",
    ),
    (
        "2a8cbe102fef7557c7561b160a1f00eaecfb81af8ed04885e5c085728a79bf3d",
        "OAI/NumberTheory/Transcendence/Schanuel/CAT/LimitGeometry.lean",
    ),
    (
        "8499f180811603441190678bd2cb3c2ae12504a08bc096df07ed4b53f96e088c",
        "OAI/NumberTheory/Transcendence/Tensor/Layout.lean",
    ),
    (
        "b86a4592464045caafb8de0cd65b261d0854d8e51e3b468b2d1226d73544eb41",
        "OAI/NumberTheory/Transcendence/Tensor/Layout/Basic.lean",
    ),
    (
        "d5a7aff6b5c70569f32896c05a3886b421504feaa7e2c1f0ddb5f03f9b827298",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Defs.lean",
    ),
    (
        "bc719f46d9a7e0c8ca4ccd3e7a0da69d971068baa92197699b1c1cdefd26418f",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Basic.lean",
    ),
    (
        "49e8c8305a28895deaa369774ac64fc078bab35372dc87c9667f5bf0173c0e51",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IRes.lean",
    ),
    (
        "cbf90cb0513d94db9d6b659ca6d4c0e1afd3e5181bd30b6f257a1387caabf03f",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Expansion.lean",
    ),
    (
        "7b6c5a1dd625005320fcd6ce5c159f6354cf7ddd7df0ee8ec6c1627a85da19f0",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean",
    ),
    (
        "fc0375a2847d95de942d8911ccdb00c3ec6b22e2d7b655f8b60ba41367d7c4bc",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Pure.lean",
    ),
    (
        "8846b1230e93e9fc666d9db996cf1ae3cc88c342a9633dc6e214f8afdde91770",
        "OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean",
    ),
    (
        "f78262a4acdc9c494fec63b4d3251ee62cbcbc4173cb1afaf89320771190ce7e",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/IResAPI.lean",
    ),
    (
        "49e74d96b9fd8f5050a73edbf570b984c4c49c2d1f4e090a67db1222f6589163",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Restrictions.lean",
    ),
    (
        "b65ad7b0d0d2e70a3ca3b509b42be906c24a6bdd585edf8fa6ae6543a3d88466",
        "OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean",
    ),
    (
        "2a2d3856732ab4af34ad8d29ae714b32a07840ec4f17312e1e5796f8174d9409",
        "OAI/NumberTheory/Transcendence/Arith/Adelic/Defs.lean",
    ),
    (
        "633dfe06fc9207a9b1aae00351a818086b5747fe445a4d70e99c6c9af4602e3f",
        "OAI/NumberTheory/Transcendence/Tensor/Price.lean",
    ),
    (
        "1b8c4104b9b0745642a306b69069f38026b5aa04cd3632a7c22125e5560b85f4",
        "OAI/NumberTheory/Transcendence/Tensor/SensorTwo/Spec.lean",
    ),
    (
        "a52c16a67f342b4f8e2bf17254715de37b7703af58b073b68d75d0e5b2cc0b4e",
        "OAI/NumberTheory/Transcendence/Tensor/SensorTwo/FlatSpec.lean",
    ),
    (
        "5918e122121269be3ad83a75bda3e2c1acb7798f4c218aee3e49bdf410d16d0b",
        "OAI/NumberTheory/Transcendence/Tensor/Flat/Defs.lean",
    ),
    (
        "c819e004d688de160f6afb5bd4e467566ee081adfcdf8bf09f7974544b30fbbf",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean",
    ),
    (
        "afc67d254967b28d3c5380579d584b78bb2de81bfa4fc183a4e897bf6cb5ad05",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Cost.lean",
    ),
    (
        "7d17a8ee3a996275b26b0d2325033fc470276e915c68d6f63b47601ba1bd8bb0",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean",
    ),
    (
        "6143c345f524802c5db8ee6552ada4fb2141063fe5b85b0cbfdc575d37056bd7",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/API.lean",
    ),
    (
        "4c830d4b1ea63d02d72e71b84eb01993990c444229d32ead562c9886928cdace",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Soft.lean",
    ),
    (
        "fa3cf059539e772f60a1be3d572fbbead48e678a98ae50ee664a6f04aa12174f",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean",
    ),
    (
        "facdd70041889c56d62b382db0854855132f22a3b57ac882e9a2863b354ee24b",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Sum.lean",
    ),
    (
        "60461cc277d6f0883cc3fceeac77a4b1fed6651f0331fc7fa8024c58ee2ddeab",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean",
    ),
    (
        "2ac249e1cdb51833d25250e9fb88eab3b42ce091a2b920bc52d9ec87ead9b25c",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean",
    ),
    (
        "b59f9494b0ee23059bf39708b00126ee5e3c07771d8ad4ba3507617a9bb9e5d9",
        "OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Defs.lean",
    ),
    (
        "1f9b9647f2da0e38571ef746f15b65c5293042ad23ce57985f586410af835adc",
        "OAI/NumberTheory/Transcendence/Tensor/Price/Basic.lean",
    ),
    (
        "5929e3e64c51d472bebd7c2741c474dc2c1ac76918d5fef3e14809a06741e0a4",
        "OAI/NumberTheory/Transcendence/Tensor/Price/Power.lean",
    ),
    (
        "2c4de3c33059cacf22ebe4ea7db1cccd7ed2a321c54d027a17fec9c1f83488aa",
        "OAI/NumberTheory/Transcendence/Tensor/Price/Sums.lean",
    ),
    (
        "34d295cf42adc411fd9f3239376d3c6463df150c112b46009748151882e0764e",
        "OAI/NumberTheory/Transcendence/Tensor/Flat/Profile.lean",
    ),
    (
        "f22f22dfc68bc1493ba64fa7b11b3e8c4699a2a60982f8d83942b84cb983bf77",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean",
    ),
    (
        "4afda38f801b27672d52e83267eda5c5cab128a7fd30e07b4264cc7c67789f9d",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Basic.lean",
    ),
    (
        "47a888398ce6847df2900227fe9f9815b3d45679f587113c9a566da229cb2643",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Singleton.lean",
    ),
    (
        "d3b130417abc8062873a602fbe53bbfbde72b2475e0e46d058c1d6d7090a9eb8",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Layout.lean",
    ),
    (
        "87019a1d0238a6670053a495210dba6b107da20d49dd7bf6d3d5367c1daded8c",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Semiring.lean",
    ),
    (
        "e62d3e81037dd0ad068d600b19e839e351764f3feb505e0ea55aed6c3c6fb24c",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Coordinates.lean",
    ),
    (
        "231d3318356e86266c91dfc5c21fe2d817899fe5b00db87c739099fda5fed10b",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Support.lean",
    ),
    (
        "338b818dedae347ba39d67f0925e752bc7bab91d5ba68481fbf354bcea38e2ba",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Blocks.lean",
    ),
    (
        "666aff4089abc3bf88dce01b88790440e90443e02870a9bb13add70ef67ef53b",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/DirectSum.lean",
    ),
    (
        "3cbf27b7eaff7d7036d1d2aae9d610ff6e4bac28f8e0ecc6acf6fff7b2a256ef",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Spectrum.lean",
    ),
    (
        "8b43f5e69c0b6d874d35148040f0a0c2594dd738008fbb8294d8f35b6c3129b4",
        "OAI/NumberTheory/Transcendence/Tensor/WireGeometry/LogPrice.lean",
    ),
    (
        "81d757d8887b5f03a9f6011a18ba480d4824d5ee7bcd94a04a6d7bd2423fe2cb",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Duality.lean",
    ),
    (
        "f43e40b97ddc27e512e4e0d9da1aa2e8eebacd221b942ba2240745b76a77053f",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Composition.lean",
    ),
    (
        "84fac79a665747584fbbc96915a4e308a4470a61e3b0416c7dd957c432632118",
        "OAI/NumberTheory/Transcendence/Tensor/Tropical/Separation.lean",
    ),
    (
        "4f817f79ac6e09c950f4e43c017994f4be1c1ab34f50971cc403103724b99269",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Menu.lean",
    ),
    (
        "b39fd75a7b03ea17d9d15e9c133af794b2fd38b43534bb7097721b43ff489147",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Labels.lean",
    ),
    (
        "4ab8053e945471cab8842bf9b84a5c7ba4a677f576a58d5cac8d11314ca0e3bd",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Rank.lean",
    ),
    (
        "d52fcd2d2555294c2082aaef01f8f8ef30bf85cdd0905290dc12b9cee1a0964d",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Signs.lean",
    ),
    (
        "64c5799cf30e9ecb975d3aad89ddfadb7b321001e3c9a80366e0f3510500ac5d",
        "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Mask.lean",
    ),
    (
        "1e06d3946f11de3c3552ab883614d0e9f6740fe389e9fe5c1be0b847bdd7f6ac",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Powers.lean",
    ),
    (
        "056249f55e9b930efa9f3652eef1ce7b7b8032dd940a6e0505918007fd23a34f",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Compactness.lean",
    ),
    (
        "3cc4fa57b2e3c4b42e8e6c575d0fdbd33585892a1d6d4f0e5e29bc99bca11300",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Comparison.lean",
    ),
    (
        "8be4c075f3811f3d566cb4d81a21d44346cd098ba11cdfd883db1ae75555f12f",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/CompactApprox.lean",
    ),
    (
        "d4e1c9c38d0e8850de70488f1a1ffebc56b0d21c3dba07885f2bc8832fddd699",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/LogApprox.lean",
    ),
    (
        "7fde187b029934aa54fc806ac5248e896929f9d02c0e6ff7bcae31574418001f",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/FullWidth.lean",
    ),
    (
        "eaa2e38d87a09c4c0bc81e04b6af63f48c9ebe4d7751e9520b45c40ea2ad7ef1",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/PriceImage.lean",
    ),
    (
        "fec13ecbc621d54a841d5d34a9cbb7ea73a7a56c71107d70e940d5e000e3ebdf",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Normalization.lean",
    ),
    (
        "404807821d379c57c022ec1e72aaade85f941fbfb4d16ef6e0b612fc273a99bf",
        "OAI/NumberTheory/Transcendence/PeriodRelations/Score/Basic.lean",
    ),
    (
        "0aaea70de602b0c0a874f22338bda740afc5556767fa67cc29896e0a85927f39",
        "OAI/NumberTheory/Transcendence/PeriodRelations/Score/Sectors.lean",
    ),
    (
        "1f876c587b4fd80d02e68c4b539fe88918b1c2dbea84cf2733140edac0545ae7",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/PriceLaws.lean",
    ),
    (
        "3b4469f038e9d2a1fad59d287edb90cd12633eda9990dcbda81ab2e97b328e2a",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/BaseChange.lean",
    ),
    (
        "cfb83e16df3ca1748fa1f6239ce24e31f335185050aa466b84bac35927c9c23d",
        "OAI/NumberTheory/Transcendence/Shared/GaussianAbsolute.lean",
    ),
    (
        "081d3bc5b2cd06fd0599b9249c127c68990f66e21de7ea458e7edb7ae3e64f97",
        "OAI/NumberTheory/Transcendence/Tensor/Flat/Geometry.lean",
    ),
    (
        "adc281e70022915c28e34e4f27fbf9b572337ffac12aed94c3eee134169b32c5",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/TensorPrice.lean",
    ),
    (
        "78679b132058cea7846cbf3b9706a5c1c78253ba93da03cf93dd4c7892356b8d",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Basic.lean",
    ),
    (
        "798413faf3e8d1d01ada7d203b36c22aea0c52c8fdf9b6c9b56037a16ee33f8a",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Estimates.lean",
    ),
    (
        "ad46ecd22a32023dd0dc77c6aaede54ac43349fe0e623aeba5fbc38e4bab5835",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Packing.lean",
    ),
    (
        "cbb5c2686e63f1811929f4110ef268b24f5e73d9b8d103630aee8234bb292c00",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Mask.lean",
    ),
    (
        "c9a9d7f787d886cbc2c11ae5f0e189200fdbb287b83eff05939cc95b25aa3818",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Cost.lean",
    ),
    (
        "19afc35ffae2c4f0f2276a7bdf43457439b6a028133957b7b0b1e886fa357d7d",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/SpectralPrice/Reveal.lean",
    ),
    (
        "8d8fe488c5470ab5eff95dc3b00fed4975daace8fd10879f700294b996863d31",
        "OAI/NumberTheory/ExtendedRiemannHypothesis/Marginal/LocalCost.lean",
    ),
)
LOCAL = (
    "Height",
    "Profiles",
    "Binning",
    "Envelope",
    "Midpoint",
    "Observed",
    "Repair",
    "Regularized",
    "Specialization",
    "Secant",
    "Cost",
    "Adelic",
    "RayPairing",
    "Geometry",
    "Represent",
    "Carry",
    "Calibration",
    "Angle",
    "Copies",
    "Universal",
    "Transfer",
    "Pinch",
    "Rees",
    "Interface",
    "ReesLimit",
    "Arena",
    "Reduction",
    "Return",
    "ReesDepth",
    "Signal",
    "Radial",
    "Three",
    "Realization",
    "Recovery",
    "Transport",
    "Bounds",
    "Fold",
    "Scalar",
    "Shear",
    "LocalCost",
    "Price",
    "Asymptotic",
    "Bridge",
    "Agreement",
    "Readout",
    "Energy",
    "Wires",
    "Swap",
    "Register",
    "Extension",
    "Order",
    "Blind",
    "Sample",
    "Experiment",
    "Fibres",
    "Diagonal",
    "ReadPrice",
    "Dual",
    "Leakage",
    "ReadLeak",
    "Pair",
    "Parity",
    "Triangle",
    "Width",
    "Spread",
    "Latin",
    "Region",
    "Window",
    "FiniteRegion",
    "FiniteWindow",
    "Coupled",
    "Identification",
    "Interactions",
)


def run(folder, env, *cmd):
    print("+", *map(str, cmd), flush=True)
    subprocess.run(cmd, cwd=folder, env=env, check=True)


def get_sources(folder, checkout):
    for digest, path in OPENAI:
        if checkout is None:
            url = f"https://raw.githubusercontent.com/openai/math/{MATH}/lean/{path}"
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
        if hashlib.sha256(data).hexdigest() != digest:
            raise RuntimeError(f"OpenAI source mismatch in {path}")
        target = folder / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(port(path, data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("abc", type=Path, help="Checkout of lsernau/abc-lean at " + ABC)
    parser.add_argument(
        "--openai",
        type=Path,
        help="Read the pinned files from this local "
        "openai/math checkout instead of downloading them from the pinned commit",
    )
    parser.add_argument(
        "--roots",
        action="store_true",
        help="Also build and trace the upstream abc and RH proofs. This may take hours.",
    )
    args = parser.parse_args()
    abc = args.abc.resolve()
    git = ["git", "-C", abc]
    if subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() != ABC:
        raise RuntimeError("Unexpected abc-lean commit")
    if subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=normal"]):
        raise RuntimeError("Use a clean abc-lean checkout")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "2")
    if os.name == "posix":
        import resource

        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        target = 64 * 1024**2
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        if soft != resource.RLIM_INFINITY and soft < target:
            resource.setrlimit(resource.RLIMIT_STACK, (target, hard))
    run(
        abc,
        env,
        "lake",
        "build",
        "New.ModP.Family.Entropy",
        "New.Lift.FiltrationCone.LocalPairing",
        "New.Lift.Height.Lipschitz",
        "New.Model.Adelic.Main",
        "New.Model.Gaussian.Layout.Sums",
    )
    if args.roots:
        run(abc, env, "lake", "build", "Theorems.Abc", "Theorems.Riemann")
    # Use the compiler resolved for abc-lean, not the enclosing workspace.
    prefix = Path(
        subprocess.check_output(
            ["lake", "env", "lean", "--print-prefix"], text=True, cwd=abc, env=env
        ).strip()
    )
    lean = prefix / "bin" / "lean"
    checker = prefix / "bin" / "leanchecker"
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    version = subprocess.check_output([lean, "--version"], env=env, text=True)
    if "version 4.36.0," not in version:
        raise RuntimeError(version)
    print(version.strip(), flush=True)
    base_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=abc, env=env, text=True
    ).strip()
    if set(p.stem for p in (HERE / "V87").glob("*.lean")) != set(LOCAL):
        raise RuntimeError("Module list is out of sync")
    with tempfile.TemporaryDirectory(prefix="v87-") as tmp:
        folder = Path(tmp)
        get_sources(folder, args.openai)
        (folder / "V87").mkdir()
        for mod in LOCAL:
            shutil.copyfile(HERE / f"V87/{mod}.lean", folder / f"V87/{mod}.lean")
        shutil.copy2(HERE / "Audit.lean", folder)
        env["LEAN_PATH"] = str(folder) + os.pathsep + base_path
        # leanchecker treats a target as a namespace prefix. Replay each
        # parent (notably Tensor.Layout) before any children are compiled,
        # so the invocation always sees exactly one target.
        for _, name in OPENAI:
            run(folder, env, lean, "-o", Path(name).with_suffix(".olean"), name)
            run(folder, env, checker, "-v", name[:-5].replace("/", "."))
        for mod in LOCAL:
            run(
                folder,
                env,
                lean,
                "-DwarningAsError=true",
                "-o",
                f"V87/{mod}.olean",
                f"V87/{mod}.lean",
            )
        run(folder, env, lean, "-DwarningAsError=true", "Audit.lean")
        # No local module name is a prefix of another.
        for mod in LOCAL:
            run(folder, env, checker, "-v", "V87." + mod)
        if args.roots:
            run(folder, env, lean, "-DwarningAsError=true", HERE / "Roots.lean")
    print("V87 proof replay completed")


if __name__ == "__main__":
    main()
