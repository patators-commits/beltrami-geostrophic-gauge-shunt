# Beltrami Lamb-Curl and Geostrophic Pressure-Gradient Gauge Annihilation With Unbounded-Energy Nullspace Witnesses

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25706536.svg)](https://doi.org/10.5281/zenodo.25706536)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Anchor Monograph](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25601138-blue)](https://doi.org/10.5281/zenodo.25601138)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) of stationary equilibrium nullspace factorization in 3D incompressible rotational hydrodynamics and 2D geophysical Coriolis-balanced flows: (1) proves exact Beltrami Lamb-vector annihilation u x (c u) = 0 for arbitrary alignment multiplier c together with exact Fourier-mode Helmholtz-Hodge curl and solenoidal inner-product transfer k x L = k x J_sol(k, L) (beltrami, hodge); (2) proves exact geostrophic cross-isobaric power annihilation U_geo . grad(P) = 0, exact transfer of pressure-gradient work -U . grad(P) = -U_ageo . grad(P) to the ageostrophic defect U_ageo = U - U_geo, and exact 2D geostrophic divergence annihilation div(U_geo) = 0 and convergence transfer div(U_ageo) = div(U) under mixed partial derivative symmetry (geostrophic); and (3) constructs explicit arbitrarily high kinetic-energy Beltrami and geostrophic jet witnesses (1/2 |u|^2 > M, 1/2 |U_geo|^2 > M for any M) inside the exact zero-shunt equilibrium nullspace (unbounded_energy, unified_shunt). Accompanies empirical validation across 40,944 synchronized 4-buoy North Pacific NOAA NDBC hours (2018-2024) and 3D Navier-Stokes ensembles.

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `BeltramiGeostrophicShunt.beltrami`
- `BeltramiGeostrophicShunt.hodge`
- `BeltramiGeostrophicShunt.geostrophic`
- `BeltramiGeostrophicShunt.unbounded_energy`
- `BeltramiGeostrophicShunt.unified_shunt`

## Reference Lineage (`L1`)

- **Foundational Theory:** Aleksei Voskresenskii, *Action Sufficiency, Resource Economy, and Distributed Intelligence*, Zenodo (2026), Concept DOI: [`10.5281/zenodo.25601138`](https://doi.org/10.5281/zenodo.25601138) (`v2`: [`10.5281/zenodo.25689517`](https://doi.org/10.5281/zenodo.25689517)).
- **Companion Empirical Study:** Multi-buoy 2D ageostrophic storm-surge early warning across `40,944` synchronized hours (`NOAA NDBC` North Pacific array `46050, 46089, 46029, 46041`, `2018–2024`) paired with `t = 0` 3D Navier–Stokes Beltrami–Lamb vortex-stretching diagnostics (`24^3` 3/2-dealiased).

## Independent 3-Kernel Verification

- Verified across `Lean v4.37.1`, `NanoDa`, and `con-ron` via `./scripts/verify-comparator.sh` (compatible with the [Palomar Registry](https://submit.palomar-registry.org/)).
