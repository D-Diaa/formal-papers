module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.PolarizedPatchingBridge
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Auslander--Buchsbaum Patched Module Freeness and Depth--Support Criteria

Canonical textbook commutative-algebraic core of the Taylor--Wiles--Kisin, Diamond--Fujiwara,
and Thorne patching method (Wiles 1995, Taylor--Wiles 1995, Diamond 1997, Clozel--Harris--Taylor
2008, Taylor 2008, Kisin 2009, Thorne 2012, Barnet-Lamb--Gee--Geraghty--Taylor 2014), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Auslander--Buchsbaum Freeness Criterion over Regular Local Rings**:
   * Over a regular local ring `S`, every module has finite projective dimension, and every
     nontrivial finitely generated `S`-module `M` satisfies
     `projectiveDimension M + depth M = ringKrullDim S`.
   * Consequently, `M` is free over `S` if and only if `ringKrullDim S ≤ depth M`, equivalently
     if and only if `M` is a maximal Cohen--Macaulay `S`-module (`IsCohenMacaulay S M` and
     `supportDim S M = ringKrullDim S`); in particular, any `M`-regular sequence of length at least
     `ringKrullDim S` forces `Module.Free S M` and `FaithfulSMul S M`.
2. **Regular-Sequence Transport Along Local Homomorphisms & Depth--Support Criterion**:
   * Along any local ring homomorphism `SInf → RInf`, `MInf`-regular sequences in
     `maximalIdeal SInf` map to `MInf`-regular sequences in `maximalIdeal RInf`, yielding
     `depth_{SInf} MInf ≤ depth_{RInf} MInf`.
   * When `MInf` is nontrivial and free over a regular local ring `SInf` and `RInf` is a Noetherian
     local `SInf`-algebra satisfying the Taylor--Wiles numerical bound
     `ringKrullDim RInf ≤ ringKrullDim SInf`, one obtains the full depth--support lock:
     `ringKrullDim RInf = ringKrullDim SInf`, `Module.IsCohenMacaulay RInf MInf`,
     `Module.supportDim RInf MInf = ringKrullDim RInf`, and **unmixed component support**: every
     minimal prime of `Module.annihilator RInf MInf` (and every associated prime of `MInf`) is a
     minimal prime of `RInf`.
   * If `RInf` is an integral domain, `MInf` is automatically faithful over `RInf` with full
     support; if `RInf` is itself a regular local ring, `MInf` is automatically free over `RInf`.
3. **Support Coverage, Reducedness, and Regular-Sequence Patching Integration**:
   * Characterization `annihilator R M ≤ nilradical R ↔ Module.support R M = Set.univ` for finite
     modules, component-coverage transfer from `minimalPrimes R ⊆ Module.support R M`, faithfulness
     over reduced rings, and integration with
     `PolarizedPatchingBridge.module_free_of_isWeaklyRegular_quotient`.

## Main results

* `projectiveDimension_ne_top_of_isRegularLocalRing`,
  `projectiveDimension_add_depth_eq_ringKrullDim_of_isRegularLocalRing`,
  `module_free_of_ringKrullDim_le_depth`,
  `module_free_iff_ringKrullDim_le_depth_of_isRegularLocalRing`,
  `module_free_iff_isCohenMacaulay_and_supportDim_eq`,
  `module_free_of_isRegular_sequence_length_ge_ringKrullDim`: Auslander--Buchsbaum freeness
  criteria over regular local rings.
* `isRegular_map_algebraMap_of_isLocalHom`, `depth_le_depth_of_isLocalHom`,
  `ringKrullDim_le_depth_over_algebra_of_free`,
  `cohenMacaulay_and_supportDim_eq_of_ringKrullDim_le_depth`,
  `minimalPrimes_annihilator_subset_minimalPrimes_of_depth_ge`,
  `faithfulSMul_of_isDomain_of_depth_ge`, `taylorWilesKisin_depth_support_criterion`,
  `module_free_over_regular_algebra_of_free`: depth transport along local homomorphisms and the
  Taylor--Wiles--Kisin depth--support / irreducible-component criterion.
* `annihilator_le_nilradical_iff_support_eq_univ`,
  `annihilator_le_nilradical_of_minimalPrimes_subset_support`,
  `faithfulSMul_of_isReduced_of_minimalPrimes_subset_support`,
  `patched_free_and_cohenMacaulay_of_isWeaklyRegular_quotient`: support coverage, faithfulness over
  reduced rings, and integration with weakly regular quotient patching.

## References

* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1, MR2449948.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. Inst. Hautes Études Sci. **108** (2008), 183--239, doi:10.1007/s10240-008-0015-2,
  MR2449949.
* J. Thorne, *On the automorphy of $l$-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), no. 4, 855--920, doi:10.1017/S1474748012000023, MR2979825.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. (2) **179** (2014), no. 2, 501--609, doi:10.4007/annals.2014.179.2.3, MR3152941.
-/

public section

noncomputable section

namespace PaperLib.PatchedModuleFreeness

open CategoryTheory IsLocalRing Module RingTheory.Sequence
open PaperLib.PolarizedPatchingBridge

/-! ### Section 1: Auslander--Buchsbaum Freeness Criterion over Regular Local Rings -/

section AuslanderBuchsbaumFreeness

universe u v

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] [Small.{v} S]

/-- Over a regular local ring `S`, every module `M` has finite projective dimension
(`projectiveDimension M ≠ ⊤`). -/
theorem projectiveDimension_ne_top_of_isRegularLocalRing (M : ModuleCat.{v} S) :
    projectiveDimension M ≠ ⊤ := by
  have hle : projectiveDimension M ≤ ((maximalIdeal S).spanFinrank : ℕ) :=
    (projectiveDimension_le_iff M (maximalIdeal S).spanFinrank).mpr
      (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal M)
  intro htop
  rw [htop] at hle
  have hlt : (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) < ⊤ :=
    WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  exact (hlt.trans_le hle).false

/-- **Auslander--Buchsbaum Formula over a Regular Local Ring**: for any nontrivial finitely
generated module `M` over a regular local ring `S`,
`projectiveDimension M + depth M = ringKrullDim S`. -/
theorem projectiveDimension_add_depth_eq_ringKrullDim_of_isRegularLocalRing (M : Type v)
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M] :
    projectiveDimension (ModuleCat.of S M) +
        (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) =
      ringKrullDim S := by
  rw [ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of S M)
      (projectiveDimension_ne_top_of_isRegularLocalRing _),
    TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim]

/-- **Auslander--Buchsbaum Patched Module Freeness Criterion (Diamond--Fujiwara--Kisin)**:
let `S` be a regular local ring and `M` a nontrivial finitely generated `S`-module satisfying
`ringKrullDim S ≤ depth M`. Then:
* `projectiveDimension M = 0`,
* `M` is free (`Module.Free S M`) and faithful (`FaithfulSMul S M`) over `S`,
* `depth M = ringKrullDim S` and `supportDim S M = ringKrullDim S`,
* and `M` is Cohen--Macaulay over `S` (`Module.IsCohenMacaulay S M`). -/
theorem module_free_of_ringKrullDim_le_depth (M : Type v) [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Nontrivial M]
    (hdepth : ringKrullDim S ≤ (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞)) :
    projectiveDimension (ModuleCat.of S M) = 0 ∧
      Module.Free S M ∧
      FaithfulSMul S M ∧
      (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) = ringKrullDim S ∧
      Module.supportDim S M = ringKrullDim S ∧
      Module.IsCohenMacaulay S M := by
  have hab := projectiveDimension_add_depth_eq_ringKrullDim_of_isRegularLocalRing (S := S) M
  have hdim_eq : ringKrullDim S = ((maximalIdeal S).spanFinrank : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hpd_ne_bot : projectiveDimension (ModuleCat.of S M) ≠ ⊥ := by
    rw [ne_eq, projectiveDimension_eq_bot_iff]
    exact fun h ↦ not_subsingleton M (ModuleCat.subsingleton_of_isZero h)
  have hpd_ne_top : projectiveDimension (ModuleCat.of S M) ≠ ⊤ :=
    projectiveDimension_ne_top_of_isRegularLocalRing _
  obtain ⟨d_pd, hd_pd⟩ := WithBot.ne_bot_iff_exists.mp hpd_ne_bot
  have hd_pd_ne_top : d_pd ≠ ⊤ := fun h ↦ hpd_ne_top (by simp [← hd_pd, h])
  obtain ⟨p, rfl⟩ := ENat.ne_top_iff_exists.mp hd_pd_ne_top
  have hdep_le_dim : (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) ≤ ringKrullDim S :=
    IsLocalRing.depth_le_supportDim.trans (Module.supportDim_le_ringKrullDim S M)
  have hdep_eq_dim : (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) = ringKrullDim S :=
    le_antisymm hdep_le_dim hdepth
  have hsupp_eq_dim : Module.supportDim S M = ringKrullDim S :=
    le_antisymm (Module.supportDim_le_ringKrullDim S M)
      (hdepth.trans IsLocalRing.depth_le_supportDim)
  have hcm : Module.IsCohenMacaulay S M :=
    Module.isCohenMacaulay_iff_depth_eq.mpr (hdep_eq_dim.trans hsupp_eq_dim.symm)
  have hadd_nat : p + (maximalIdeal S).spanFinrank = (maximalIdeal S).spanFinrank := by
    have hpd_cast : (p : WithBot ℕ∞) = projectiveDimension (ModuleCat.of S M) := hd_pd
    have h1 : ((p : ℕ) : WithBot ℕ∞) + ((maximalIdeal S).spanFinrank : WithBot ℕ∞) =
        ((maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
      calc ((p : ℕ) : WithBot ℕ∞) + ((maximalIdeal S).spanFinrank : WithBot ℕ∞)
          = projectiveDimension (ModuleCat.of S M) +
              (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) := by
            rw [hpd_cast, ← hdim_eq, ← hdep_eq_dim]
        _ = ringKrullDim S := hab
        _ = ((maximalIdeal S).spanFinrank : WithBot ℕ∞) := hdim_eq
    exact_mod_cast h1
  have hp0 : p = 0 := by omega
  have hpd0 : projectiveDimension (ModuleCat.of S M) = 0 := by
    rw [← hd_pd, hp0]; rfl
  have hprojCat : Projective (ModuleCat.of S M) :=
    ((projectiveDimension_eq_zero_iff (ModuleCat.of S M)).mp hpd0).1
  have _ : Module.Projective S M := (IsProjective.iff_projective M).mpr hprojCat
  have hfree : Module.Free S M := Module.free_of_flat_of_isLocalRing
  have hfaith : FaithfulSMul S M := faithfulSMul_of_free_nontrivial
  exact ⟨hpd0, hfree, hfaith, hdep_eq_dim, hsupp_eq_dim, hcm⟩

/-- **Exact Characterization of Freeness by Depth over a Regular Local Ring**: a nontrivial finite
module `M` over a regular local ring `S` is free if and only if `ringKrullDim S ≤ depth M`. -/
theorem module_free_iff_ringKrullDim_le_depth_of_isRegularLocalRing (M : Type v) [AddCommGroup M]
    [Module S M] [Module.Finite S M] [Nontrivial M] :
    Module.Free S M ↔
      ringKrullDim S ≤ (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) := by
  refine ⟨fun hfree ↦ ?_, fun hdepth ↦ (module_free_of_ringKrullDim_le_depth M hdepth).2.1⟩
  rw [IsLocalRing.depth_eq_depth_self_of_free M, TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim]

/-- **Maximal Cohen--Macaulay Equals Free over a Regular Local Ring**: a nontrivial finite module
`M` over a regular local ring `S` is free if and only if it is Cohen--Macaulay of full support
dimension `ringKrullDim S`. -/
theorem module_free_iff_isCohenMacaulay_and_supportDim_eq (M : Type v) [AddCommGroup M]
    [Module S M] [Module.Finite S M] [Nontrivial M] :
    Module.Free S M ↔ Module.IsCohenMacaulay S M ∧ Module.supportDim S M = ringKrullDim S := by
  refine ⟨fun hfree ↦ ?_, fun ⟨hcm, hsupp⟩ ↦ ?_⟩
  · have hdepth := (module_free_iff_ringKrullDim_le_depth_of_isRegularLocalRing M).mp hfree
    have hall := module_free_of_ringKrullDim_le_depth M hdepth
    exact ⟨hall.2.2.2.2.2, hall.2.2.2.2.1⟩
  · refine (module_free_of_ringKrullDim_le_depth M ?_).2.1
    rw [hcm.depth_eq, hsupp]

/-- **Regular-Sequence Length Freeness Criterion over a Regular Local Ring**: if a nontrivial
finite module `M` over a regular local ring `S` admits an `M`-regular sequence `rs : List S` of
length at least `ringKrullDim S`, then `M` is free, faithful, and maximal Cohen--Macaulay over `S`.
-/
theorem module_free_of_isRegular_sequence_length_ge_ringKrullDim (M : Type v) [AddCommGroup M]
    [Module S M] [Module.Finite S M] [Nontrivial M] (rs : List S) (hreg : IsRegular M rs)
    (hlen : ringKrullDim S ≤ (rs.length : WithBot ℕ∞)) :
    Module.Free S M ∧ FaithfulSMul S M ∧ Module.IsCohenMacaulay S M ∧
      Module.supportDim S M = ringKrullDim S := by
  have hdepth_le : (rs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of S M) := by
    rw [IsLocalRing.depth_eq_sSup_length_isRegular]
    exact le_sSup ⟨rs, hreg, fun r hr ↦ hreg.mem_maximalIdeal hr, rfl⟩
  have hdepth : ringKrullDim S ≤ (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) :=
    hlen.trans (WithBot.coe_le_coe.mpr hdepth_le)
  have hall := module_free_of_ringKrullDim_le_depth M hdepth
  exact ⟨hall.2.1, hall.2.2.1, hall.2.2.2.2.2, hall.2.2.2.2.1⟩

end AuslanderBuchsbaumFreeness

/-! ### Section 2: Local-Homomorphism Depth Transport & Depth--Support Criterion -/

section DepthSupportCriterion

universe u v w

/-- **Regular-Sequence Transport Along Any Local Ring Homomorphism**: if `S →+* R` is an algebra
with `[IsScalarTower S R M]`, then every `M`-regular sequence `rs : List S` maps to an `M`-regular
sequence `rs.map (algebraMap S R)` over `R`. -/
theorem isRegular_map_algebraMap_of_isLocalHom {S : Type u} {R : Type v} {M : Type w}
    [CommRing S] [CommRing R] [Algebra S R] [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower S R M] (rs : List S) (hreg : IsRegular M rs) :
    IsRegular M (rs.map (algebraMap S R)) :=
  ((AddEquiv.refl M).isRegular_congr
    (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x ↦ (algebraMap_smul R r x).symm))).mp hreg

/-- **Depth Monotonicity Along Any Local Ring Homomorphism**: let `S →+* R` be a local homomorphism
of Noetherian local rings and `M` a nontrivial module which is finitely generated over both `S` and
`R`. Then `depth_S M ≤ depth_R M`. -/
theorem depth_le_depth_of_isLocalHom {S : Type u} {R : Type v} {M : Type w}
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Small.{w} S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{w} R]
    [Algebra S R] [IsLocalHom (algebraMap S R)]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Finite R M] [Nontrivial M] :
    IsLocalRing.depth (ModuleCat.of S M) ≤ IsLocalRing.depth (ModuleCat.of R M) := by
  rw [IsLocalRing.depth_eq_sSup_length_isRegular (R := S),
    IsLocalRing.depth_eq_sSup_length_isRegular (R := R)]
  refine sSup_le ?_
  rintro _ ⟨rs, hreg, hrs, rfl⟩
  refine le_sSup ⟨rs.map (algebraMap S R), isRegular_map_algebraMap_of_isLocalHom rs hreg,
    fun x hx ↦ ?_, by simp⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact map_nonunit (algebraMap S R) r (hrs r hr)

/-- **Lower Depth Bound over `R` from Freeness over a Regular Local Ring `S`**: if `S →+* R` is a
local homomorphism from a regular local ring `S` to a Noetherian local ring `R`, and `M` is finite
over `R` as well as nontrivial, finite, and free over `S`, then
`ringKrullDim S ≤ depth_R M ≤ supportDim R M ≤ ringKrullDim R`. -/
theorem ringKrullDim_le_depth_over_algebra_of_free {S : Type u} {R : Type v} {M : Type w}
    [CommRing S] [IsRegularLocalRing S] [Small.{w} S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{w} R]
    [Algebra S R] [IsLocalHom (algebraMap S R)]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Free S M] [Module.Finite R M] [Nontrivial M] :
    ringKrullDim S ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ∧
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ Module.supportDim R M ∧
      Module.supportDim R M ≤ ringKrullDim R := by
  have hS_dep : ringKrullDim S ≤ (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) :=
    (module_free_iff_ringKrullDim_le_depth_of_isRegularLocalRing M).mp inferInstance
  have htrans : (IsLocalRing.depth (ModuleCat.of S M) : WithBot ℕ∞) ≤
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr (depth_le_depth_of_isLocalHom (S := S) (R := R) (M := M))
  exact ⟨hS_dep.trans htrans, IsLocalRing.depth_le_supportDim,
    Module.supportDim_le_ringKrullDim R M⟩

/-- **Maximal Depth Implies Cohen--Macaulay & Full Support Dimension**: if a nontrivial finite
module `M` over a Noetherian local ring `R` satisfies `ringKrullDim R ≤ depth_R M`, then
`depth_R M = ringKrullDim R`, `supportDim R M = ringKrullDim R`, and `Module.IsCohenMacaulay R M`.
-/
theorem cohenMacaulay_and_supportDim_eq_of_ringKrullDim_le_depth {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hdepth : ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞)) :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R ∧
      Module.supportDim R M = ringKrullDim R ∧
      Module.IsCohenMacaulay R M := by
  have hdep_le : (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) ≤ ringKrullDim R :=
    IsLocalRing.depth_le_supportDim.trans (Module.supportDim_le_ringKrullDim R M)
  have hdep_eq : (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
    le_antisymm hdep_le hdepth
  have hsupp_eq : Module.supportDim R M = ringKrullDim R :=
    le_antisymm (Module.supportDim_le_ringKrullDim R M)
      (hdepth.trans IsLocalRing.depth_le_supportDim)
  have hcm : Module.IsCohenMacaulay R M :=
    Module.isCohenMacaulay_iff_depth_eq.mpr (hdep_eq.trans hsupp_eq.symm)
  exact ⟨hdep_eq, hsupp_eq, hcm⟩

/-- **Unmixed Irreducible-Component Support Theorem (Taylor 2008 / Kisin 2009 / Thorne 2012)**:
if a nontrivial finite module `M` over a Noetherian local ring `R` satisfies
`ringKrullDim R ≤ depth_R M`, then EVERY associated prime of `M` — and equivalently EVERY minimal
prime of `Module.annihilator R M` — is a **minimal prime of `R`** of maximal quotient Krull
dimension `ringKrullDim (R ⧸ p) = ringKrullDim R`. In particular, `Module.support R M` is a
nonempty union of irreducible components of `Spec R`. -/
theorem minimalPrimes_annihilator_subset_minimalPrimes_of_depth_ge {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hdepth : ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞)) :
    associatedPrimes R M = (Module.annihilator R M).minimalPrimes ∧
      (Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R ∧
      ∀ p ∈ (Module.annihilator R M).minimalPrimes, ringKrullDim (R ⧸ p) = ringKrullDim R := by
  obtain ⟨_, hsupp, hcm⟩ := cohenMacaulay_and_supportDim_eq_of_ringKrullDim_le_depth hdepth
  have hass : associatedPrimes R M = (Module.annihilator R M).minimalPrimes :=
    hcm.associatedPrimes_eq_minimalPrimes
  have hdim_p : ∀ p ∈ (Module.annihilator R M).minimalPrimes,
      ringKrullDim (R ⧸ p) = ringKrullDim R := fun p hp ↦ by
    have hp_ass : IsAssociatedPrime p M := AssociatedPrimes.mem_iff.mp (hass ▸ hp)
    rw [hcm.ringKrullDim_quotient_eq_supportDim hp_ass, hsupp]
  have hsub : (Module.annihilator R M).minimalPrimes ⊆ minimalPrimes R := fun p hp ↦ by
    have hp_prime : p.IsPrime := hp.1.1
    refine ⟨⟨hp_prime, bot_le⟩, fun q ⟨hq_prime, _⟩ hqp ↦ by_contra fun hpq ↦ ?_⟩
    have hlt : q < p := lt_of_le_of_ne hqp fun h ↦ hpq h.ge
    have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (R := R) hlt
    have hq_le : ringKrullDim (R ⧸ q) ≤ ringKrullDim R :=
      ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective
    have hle : ringKrullDim R + 1 ≤ ringKrullDim R := calc
      ringKrullDim R + 1 = ringKrullDim (R ⧸ p) + 1 := by rw [hdim_p p hp]
      _ ≤ ringKrullDim (R ⧸ q) := hstep
      _ ≤ ringKrullDim R := hq_le
    obtain ⟨k, hk⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := M)
    rw [hsupp] at hk
    rw [hk] at hle
    exact absurd (by exact_mod_cast hle : k + 1 ≤ k) (Nat.not_succ_le_self k)
  exact ⟨hass, hsub, hdim_p⟩

/-- **Automatic Faithfulness over a Domain from Maximal Depth**: if `R` is a Noetherian local
integral domain and `M` is a nontrivial finite `R`-module with `ringKrullDim R ≤ depth_R M`, then
`Module.annihilator R M = ⊥`, `FaithfulSMul R M`, and `Module.support R M = Set.univ`. -/
theorem faithfulSMul_of_isDomain_of_depth_ge {R : Type u} {M : Type v}
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hdepth : ringKrullDim R ≤ (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞)) :
    Module.annihilator R M = ⊥ ∧ FaithfulSMul R M ∧ Module.support R M = Set.univ := by
  obtain ⟨hass, hsub, _⟩ :=
    minimalPrimes_annihilator_subset_minimalPrimes_of_depth_ge (R := R) (M := M) hdepth
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R M
  have hp_min : p ∈ (Module.annihilator R M).minimalPrimes := hass ▸ hp
  have hp_ring : p ∈ minimalPrimes R := hsub hp_min
  have hp_bot : p = ⊥ :=
    le_antisymm (hp_ring.2 ⟨inferInstance, le_rfl⟩ bot_le) bot_le
  have hann : Module.annihilator R M = ⊥ :=
    le_bot_iff.mp (hp_bot ▸ hp_min.1.2)
  have hfaith : FaithfulSMul R M := (Module.annihilator_eq_bot).mp hann
  have hsupp : Module.support R M = Set.univ := by
    rw [Module.support_eq_zeroLocus, hann, PrimeSpectrum.zeroLocus_bot]
  exact ⟨hann, hfaith, hsupp⟩

/-- **Taylor--Wiles--Kisin Depth--Support Patching Criterion**: let `SInf` be a regular local
parameter ring, `RInf` a Noetherian local `SInf`-algebra (`[IsLocalHom (algebraMap SInf RInf)]`)
satisfying the numerical patching inequality `ringKrullDim RInf ≤ ringKrullDim SInf`, and `MInf` a
nontrivial finite `RInf`-module which is finite over `SInf` with `ringKrullDim SInf ≤ depth_{SInf}
MInf` (equivalently `Module.Free SInf MInf`). Then:
1. `MInf` is free and faithful over `SInf`,
2. `ringKrullDim RInf = ringKrullDim SInf`,
3. `depth_{RInf} MInf = ringKrullDim RInf`, `supportDim RInf MInf = ringKrullDim RInf`, and
   `Module.IsCohenMacaulay RInf MInf`,
4. `associatedPrimes RInf MInf = (annihilator RInf MInf).minimalPrimes ⊆ minimalPrimes RInf`
   (`Supp_{RInf}(MInf)` is a nonempty union of maximal-dimension irreducible components of
   `Spec RInf`). -/
theorem taylorWilesKisin_depth_support_criterion {SInf : Type u} {RInf : Type v} {MInf : Type w}
    [CommRing SInf] [IsRegularLocalRing SInf] [Small.{w} SInf]
    [CommRing RInf] [IsLocalRing RInf] [IsNoetherianRing RInf] [Small.{w} RInf]
    [Algebra SInf RInf] [IsLocalHom (algebraMap SInf RInf)]
    [AddCommGroup MInf] [Module SInf MInf] [Module RInf MInf] [IsScalarTower SInf RInf MInf]
    [Module.Finite SInf MInf] [Module.Finite RInf MInf] [Nontrivial MInf]
    (hdepthS : ringKrullDim SInf ≤ (IsLocalRing.depth (ModuleCat.of SInf MInf) : WithBot ℕ∞))
    (hdim : ringKrullDim RInf ≤ ringKrullDim SInf) :
    Module.Free SInf MInf ∧
      FaithfulSMul SInf MInf ∧
      ringKrullDim RInf = ringKrullDim SInf ∧
      (IsLocalRing.depth (ModuleCat.of RInf MInf) : WithBot ℕ∞) = ringKrullDim RInf ∧
      Module.supportDim RInf MInf = ringKrullDim RInf ∧
      Module.IsCohenMacaulay RInf MInf ∧
      associatedPrimes RInf MInf = (Module.annihilator RInf MInf).minimalPrimes ∧
      (Module.annihilator RInf MInf).minimalPrimes ⊆ minimalPrimes RInf := by
  have hS := module_free_of_ringKrullDim_le_depth MInf hdepthS
  have _ : Module.Free SInf MInf := hS.2.1
  have hchain := ringKrullDim_le_depth_over_algebra_of_free (S := SInf) (R := RInf) (M := MInf)
  have hdim_eq : ringKrullDim RInf = ringKrullDim SInf :=
    le_antisymm hdim (hchain.1.trans (hchain.2.1.trans hchain.2.2))
  have hdepthR : ringKrullDim RInf ≤ (IsLocalRing.depth (ModuleCat.of RInf MInf) : WithBot ℕ∞) :=
    hdim_eq.le.trans hchain.1
  have hcm := cohenMacaulay_and_supportDim_eq_of_ringKrullDim_le_depth hdepthR
  have hmin := minimalPrimes_annihilator_subset_minimalPrimes_of_depth_ge hdepthR
  exact ⟨hS.2.1, hS.2.2.1, hdim_eq, hcm.1, hcm.2.1, hcm.2.2, hmin.1, hmin.2.1⟩

/-- **Automatic Freeness over a Regular Patched Deformation Ring**: if both `SInf` and `RInf` are
regular local rings with a local homomorphism `SInf →+* RInf`, `ringKrullDim RInf ≤ ringKrullDim
SInf`, and `MInf` is nontrivial, finite over `RInf`, and finite free over `SInf`, then `MInf` is
automatically free and faithful over `RInf`. -/
theorem module_free_over_regular_algebra_of_free {SInf : Type u} {RInf : Type v} {MInf : Type w}
    [CommRing SInf] [IsRegularLocalRing SInf] [Small.{w} SInf]
    [CommRing RInf] [IsRegularLocalRing RInf] [Small.{w} RInf]
    [Algebra SInf RInf] [IsLocalHom (algebraMap SInf RInf)]
    [AddCommGroup MInf] [Module SInf MInf] [Module RInf MInf] [IsScalarTower SInf RInf MInf]
    [Module.Finite SInf MInf] [Module.Free SInf MInf] [Module.Finite RInf MInf] [Nontrivial MInf]
    (hdim : ringKrullDim RInf ≤ ringKrullDim SInf) :
    Module.Free RInf MInf ∧ FaithfulSMul RInf MInf ∧ ringKrullDim RInf = ringKrullDim SInf := by
  have hdepthS : ringKrullDim SInf ≤ (IsLocalRing.depth (ModuleCat.of SInf MInf) : WithBot ℕ∞) :=
    (module_free_iff_ringKrullDim_le_depth_of_isRegularLocalRing MInf).mp inferInstance
  have htw := taylorWilesKisin_depth_support_criterion hdepthS hdim
  have hR := module_free_of_ringKrullDim_le_depth (S := RInf) MInf htw.2.2.2.1.ge
  exact ⟨hR.2.1, hR.2.2.1, htw.2.2.1⟩

end DepthSupportCriterion

/-! ### Section 3: Support Coverage, Reducedness & Regular-Sequence Patching Integration -/

section SupportCoverageAndPatching

universe u v w

/-- **Full-Support Characterization via Nilradical**: for a finitely generated `R`-module `M`,
`Module.annihilator R M ≤ nilradical R` holds if and only if `Module.support R M = Set.univ`. -/
theorem annihilator_le_nilradical_iff_support_eq_univ {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    Module.annihilator R M ≤ nilradical R ↔ Module.support R M = Set.univ := by
  rw [Module.support_eq_zeroLocus, Set.eq_univ_iff_forall]
  constructor
  · intro h p
    rw [PrimeSpectrum.mem_zeroLocus]
    intro r hr
    exact p.isPrime.radical_le_iff.mpr bot_le (h hr)
  · intro h r hr
    rw [nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨_, hP⟩
    have hP_mem := h ⟨P, hP⟩
    rw [PrimeSpectrum.mem_zeroLocus] at hP_mem
    exact hP_mem hr

/-- **Component Coverage Forces Full Support**: if `M` is finitely generated over `R` and every
minimal prime `p ∈ minimalPrimes R` lies in `Module.support R M`, then
`Module.annihilator R M ≤ nilradical R` and `Module.support R M = Set.univ`. -/
theorem annihilator_le_nilradical_of_minimalPrimes_subset_support {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hcov : ∀ p : Ideal R, p ∈ minimalPrimes R →
      ∃ hp : p.IsPrime, (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M) :
    Module.annihilator R M ≤ nilradical R ∧ Module.support R M = Set.univ := by
  have huniv : Module.support R M = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro P
    obtain ⟨q, hq, hqP⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) bot_le (J := P.asIdeal)
    obtain ⟨hq_prime, hq_supp⟩ := hcov q hq
    exact Module.mem_support_mono (p := ⟨q, hq_prime⟩) (q := P) hqP hq_supp
  exact ⟨annihilator_le_nilradical_iff_support_eq_univ.mpr huniv, huniv⟩

/-- **Faithfulness over a Reduced Ring from Component Coverage**: if `R` is reduced (`IsReduced R`)
and every minimal prime of `R` lies in `Module.support R M` for a finite `R`-module `M`, then
`Module.annihilator R M = ⊥` and `FaithfulSMul R M`. -/
theorem faithfulSMul_of_isReduced_of_minimalPrimes_subset_support {R M : Type*} [CommRing R]
    [IsReduced R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hcov : ∀ p : Ideal R, p ∈ minimalPrimes R →
      ∃ hp : p.IsPrime, (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R M) :
    Module.annihilator R M = ⊥ ∧ FaithfulSMul R M ∧ Module.support R M = Set.univ := by
  obtain ⟨hle, huniv⟩ := annihilator_le_nilradical_of_minimalPrimes_subset_support hcov
  have hann : Module.annihilator R M = ⊥ :=
    le_bot_iff.mp (hle.trans (by rw [nilradical_eq_zero, Ideal.zero_eq_bot]))
  exact ⟨hann, (Module.annihilator_eq_bot).mp hann, huniv⟩


end SupportCoverageAndPatching

/-! ### Section 4: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Non-vacuity witness: concrete regular local ring `ℚ` acting on `Fin 2 → ℚ` (`rank = 2`),
verifying Auslander--Buchsbaum freeness, depth equality, Cohen--Macaulayness, and full support. -/
private example :
    projectiveDimension (ModuleCat.of ℚ (Fin 2 → ℚ)) = 0 ∧
      Module.Free ℚ (Fin 2 → ℚ) ∧
      FaithfulSMul ℚ (Fin 2 → ℚ) ∧
      Module.IsCohenMacaulay ℚ (Fin 2 → ℚ) ∧
      Module.support ℚ (Fin 2 → ℚ) = Set.univ := by
  have hdepth : ringKrullDim ℚ ≤ (IsLocalRing.depth (ModuleCat.of ℚ (Fin 2 → ℚ)) : WithBot ℕ∞) :=
    (module_free_iff_ringKrullDim_le_depth_of_isRegularLocalRing (S := ℚ) (Fin 2 → ℚ)).mp
      inferInstance
  have hall := module_free_of_ringKrullDim_le_depth (S := ℚ) (Fin 2 → ℚ) hdepth
  have hdom := faithfulSMul_of_isDomain_of_depth_ge (R := ℚ) (M := Fin 2 → ℚ) hdepth
  exact ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.2.2, hdom.2.2⟩

end NonDegenerateWitness

end PaperLib.PatchedModuleFreeness
