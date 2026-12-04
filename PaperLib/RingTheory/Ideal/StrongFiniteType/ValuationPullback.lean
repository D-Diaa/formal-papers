module

public import PaperLib.RingTheory.KrullDimension.Valuation
public import PaperLib.RingTheory.Ideal.StrongFiniteType.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Residue-Field Pullbacks of Discrete Valuation Rings and Strong Finite Type Ascent

For a discrete valuation ring `W` (`[CommRing W] [IsDomain W] [IsDiscreteValuationRing W]`) with
maximal ideal `𝔪_W = IsLocalRing.maximalIdeal W`, a surjective ring homomorphism `ρ : W →+* κ`
onto a field `κ` with `RingHom.ker ρ = 𝔪_W`, and a subring `R : Subring κ`, the pullback subring
`T := R.comap ρ : Subring W` (the classical `D + M` construction, including the canonical
specialization `IsLocalRing.residuePullbackSubring R` for `ρ = IsLocalRing.residue W`) inherits a
rigid ideal-theoretic structure and preserves Arnold's strong finite type (`PaperLib.Ring.IsSFT`)
property without any characteristic hypothesis, all proved under standard Lean axioms:

1. **Conductor ideal, quotient isomorphism, uniformizer localization, and prime dichotomy**:
   `T` is an integral domain (`Subring.instIsDomainSubtypeMem`); `𝔪_W` pulls back to a prime ideal
   `PaperLib.RingHom.pullbackConductorIdeal ρ R :=
   (IsLocalRing.maximalIdeal W).comap (R.comap ρ).subtype` of `T` on which
   `PaperLib.RingHom.pullbackRestrict ρ R : R.comap ρ →+* R` vanishes, inducing
   `PaperLib.RingHom.pullbackConductorQuotientEquiv :
   ((R.comap ρ) ⧸ PaperLib.RingHom.pullbackConductorIdeal ρ R) ≃+* R`. For any uniformizer `π : W`
   (`Irreducible π`), `π` lies in `T` as `PaperLib.Irreducible.pullbackUniformizer hπ hker R`, its
   localization away inside any fraction field `K` of `W` satisfies `IsLocalization.Away π_T K`, and
   every prime ideal `P` of `T` satisfies `π_T ∉ P → P = ⊥` and
   `π_T ∈ P → PaperLib.RingHom.pullbackConductorIdeal ρ R ≤ P`.
2. **Local pullback and two-dimensional prime spectrum**:
   when `[IsLocalRing R]`, `R.comap ρ` is local (`PaperLib.RingHom.isLocalRing_subring_comap`) with
   unit reflection along `PaperLib.RingHom.pullbackRestrict ρ R`, unique maximal ideal
   `PaperLib.RingHom.pullbackMaximalIdeal ρ R`, and residue-field isomorphisms
   `PaperLib.RingHom.pullbackMaximalQuotientEquiv` and
   `PaperLib.RingHom.pullbackSubringResidueFieldEquiv`. Over a one-dimensional local domain `R`, the
   prime ideals of `R.comap ρ` form the strict chain
   `⊥ < PaperLib.RingHom.pullbackConductorIdeal ρ R < PaperLib.RingHom.pullbackMaximalIdeal ρ R`,
   exhausting `PrimeSpectrum (R.comap ρ)` and giving `ringKrullDim (R.comap ρ) = 2`.
3. **Characteristic-free SFT ascent and `IsLocalRing.residuePullbackSubring` specializations**:
   `PaperLib.IsDiscreteValuationRing.isSFT_subring_comap` proves
   `PaperLib.Ring.IsSFT R → PaperLib.Ring.IsSFT (R.comap ρ)` via minimal `addVal` square absorption
   in `PaperLib.RingHom.pullbackConductorIdeal` and `(y + z)^2 = y(y + 2z) + z^2` on lifted SFT
   generators, with direct specializations to `IsLocalRing.residuePullbackSubring R`.
4. **One- and two-dimensional local non-Noetherian SFT domains**:
   applying SFT ascent to `PowerSeries (RatFunc k)` shows that Seidenberg's one-dimensional local
   non-Noetherian domain `ValuationRing.seidenbergSubring k` (`k = ℚ` specialized) is SFT, and a
   second pullback inside `PowerSeries (FractionRing (ValuationRing.seidenbergSubring k))` yields
   the two-dimensional local non-Noetherian SFT domain
   `PaperLib.ValuationRing.iteratedSeidenbergSubring k`.

## Main definitions

* `PaperLib.RingHom.pullbackConductorIdeal`: contraction of `IsLocalRing.maximalIdeal W` to
  `R.comap ρ`.
* `PaperLib.RingHom.pullbackRestrict`, `PaperLib.RingHom.pullbackRestrictLift`: restriction
  `R.comap ρ →+* R` and set-theoretic right-inverse lift.
* `PaperLib.RingHom.pullbackMaximalIdeal`, `PaperLib.RingHom.pullbackMaximalQuotientEquiv`,
  `PaperLib.RingHom.pullbackConductorQuotientEquiv`,
  `PaperLib.RingHom.pullbackSubringResidueFieldEquiv`: pullback maximal ideal and quotient/residue
  field ring isomorphisms.
* `PaperLib.Irreducible.pullbackUniformizer`: uniformizer of `W` viewed inside `R.comap ρ`.
* `PaperLib.IsLocalRing.residuePullbackConductorIdeal`,
  `PaperLib.IsLocalRing.residuePullbackRestrict`,
  `PaperLib.IsLocalRing.residuePullbackRestrictLift`,
  `PaperLib.IsLocalRing.residuePullbackConductorQuotientEquiv`,
  `PaperLib.IsLocalRing.residuePullbackResidueFieldEquiv`,
  `PaperLib.Irreducible.residuePullbackUniformizer`: canonical specializations to
  `IsLocalRing.residuePullbackSubring R`.
* `PaperLib.ValuationRing.iteratedSeidenbergSubring`: two-dimensional local non-Noetherian iterated
  Seidenberg pullback subring.

## Main results

* `PaperLib.Irreducible.isLocalizationAway_subring_comap`,
  `PaperLib.IsDiscreteValuationRing.eq_bot_of_isPrime_of_pullbackUniformizer_notMem`,
  `PaperLib.IsDiscreteValuationRing.pullbackConductorIdeal_le_of_isPrime_of_mem`.
* `PaperLib.RingHom.isUnit_subring_comap_iff`, `PaperLib.RingHom.isLocalRing_subring_comap`,
  `PaperLib.RingHom.maximalIdeal_subring_comap`,
  `PaperLib.IsDiscreteValuationRing.eq_bot_or_eq_pullbackConductorIdeal_or_eq_pullbackMaximalIdeal`,
  `PaperLib.IsDiscreteValuationRing.primeSpectrum_subring_comap_univ`,
  `PaperLib.IsDiscreteValuationRing.ringKrullDim_subring_comap_eq_two`.
* `PaperLib.IsDiscreteValuationRing.exists_mem_ne_zero_sq_mem_span_of_le_pullbackConductorIdeal`,
  `PaperLib.IsDiscreteValuationRing.isSFT_subring_comap`.
* `PaperLib.IsLocalRing.instIsLocalRingResiduePullbackSubring`,
  `PaperLib.IsLocalRing.ringKrullDim_residuePullbackSubring_eq_two`,
  `PaperLib.IsLocalRing.instIsSFTResiduePullbackSubring`.
* `PaperLib.ValuationRing.instIsSFTSeidenbergSubring`,
  `PaperLib.ValuationRing.isSFT_seidenbergSubring_rat`,
  `PaperLib.ValuationRing.instIsLocalRingIteratedSeidenberg`,
  `PaperLib.ValuationRing.instIsSFTIteratedSeidenberg`,
  `PaperLib.ValuationRing.ringKrullDim_iteratedSeidenberg`,
  `PaperLib.ValuationRing.not_isNoetherianRing_iteratedSeidenberg`,
  `PaperLib.ValuationRing.iteratedSeidenberg_rat_summary`.

## References

* Jimmy T. Arnold, *Krull Dimension in Power Series Rings*, Transactions of the American
  Mathematical Society, 1973, `doi:10.1090/s0002-9947-1973-0316451-8`.
* John T. Condo, Jim Coykendall, and David E. Dobbs, *Formal power series rings over
  zero-dimensional SFT-rings*, Communications in Algebra, 1996, `doi:10.1080/00927879608542649`.
* Robert Gilmer, *Multiplicative Ideal Theory*, Queen's University, Kingston, Ontario, 1968.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics,
  vol. 8, Cambridge University Press, 1987, `ISBN 978-1-139-17176-2`,
  `doi:10.1017/cbo9781139171762`.
* Nicolas Bourbaki, *Commutative Algebra. Chapters 1--7*, Elements of Mathematics, Springer,
  Berlin, 1989, `ISBN 3-540-19371-5`.
-/

public section

/-! ### 1. Conductor Ideal, Quotient Isomorphism, Localization, and Prime Dichotomy -/

namespace PaperLib.RingHom

section ConductorAndQuotient

variable {W κ : Type*} [CommRing W] [_root_.IsLocalRing W] [CommRing κ]

/-- Contraction `(IsLocalRing.maximalIdeal W).comap (R.comap ρ).subtype` of `𝔪_W` to
`R.comap ρ`. -/
@[expose]
def pullbackConductorIdeal (ρ : W →+* κ) (R : Subring κ) : Ideal (R.comap ρ) :=
  (_root_.IsLocalRing.maximalIdeal W).comap (R.comap ρ).subtype

/-- Definitional unfolding of `PaperLib.RingHom.pullbackConductorIdeal`. -/
theorem pullbackConductorIdeal_def (ρ : W →+* κ) (R : Subring κ) :
    pullbackConductorIdeal ρ R = (_root_.IsLocalRing.maximalIdeal W).comap (R.comap ρ).subtype :=
  rfl

@[simp, grind =] theorem mem_pullbackConductorIdeal_iff {ρ : W →+* κ} {R : Subring κ}
    {x : R.comap ρ} :
    x ∈ pullbackConductorIdeal ρ R ↔ (x : W) ∈ _root_.IsLocalRing.maximalIdeal W :=
  Iff.rfl

/-- When `RingHom.ker ρ = IsLocalRing.maximalIdeal W`, every `w ∈ 𝔪_W` lies in `R.comap ρ`. -/
theorem mem_subring_comap_of_mem_maximalIdeal {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) {w : W}
    (hw : w ∈ _root_.IsLocalRing.maximalIdeal W) : w ∈ R.comap ρ := by
  rw [Subring.mem_comap, _root_.RingHom.mem_ker.mp (hker.symm ▸ hw)]
  exact R.zero_mem

/-- When `RingHom.ker ρ = IsLocalRing.maximalIdeal W`, `(𝔪_W : Set W) ⊆ R.comap ρ`. -/
theorem maximalIdeal_subset_subring_comap {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    (_root_.IsLocalRing.maximalIdeal W : Set W) ⊆ R.comap ρ :=
  fun _ hw ↦ mem_subring_comap_of_mem_maximalIdeal hker R hw

/-- When `RingHom.ker ρ = IsLocalRing.maximalIdeal W`, an element `x : R.comap ρ` belongs to
`PaperLib.RingHom.pullbackConductorIdeal ρ R` iff `ρ x = 0`. -/
theorem mem_pullbackConductorIdeal_iff_map_eq_zero {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    {x : R.comap ρ} :
    x ∈ pullbackConductorIdeal ρ R ↔ ρ x = 0 := by
  rw [mem_pullbackConductorIdeal_iff, ← hker, _root_.RingHom.mem_ker]

end ConductorAndQuotient

section RestrictMap

variable {W κ : Type*} [CommRing W] [CommRing κ]

/-- Restriction `ρ|_T : R.comap ρ →+* R` of `ρ : W →+* κ` to `R.comap ρ` and `R : Subring κ`. -/
@[expose]
def pullbackRestrict (ρ : W →+* κ) (R : Subring κ) : R.comap ρ →+* R :=
  (ρ.comp (R.comap ρ).subtype).codRestrict R fun x ↦ x.2

/-- Definitional unfolding of `PaperLib.RingHom.pullbackRestrict`. -/
theorem pullbackRestrict_def (ρ : W →+* κ) (R : Subring κ) :
    pullbackRestrict ρ R = (ρ.comp (R.comap ρ).subtype).codRestrict R fun x ↦ x.2 := rfl

@[simp, grind =] theorem coe_pullbackRestrict_apply (ρ : W →+* κ) (R : Subring κ)
    (x : R.comap ρ) :
    (pullbackRestrict ρ R x : κ) = ρ x := rfl

@[simp] theorem subtype_comp_pullbackRestrict (ρ : W →+* κ) (R : Subring κ) :
    R.subtype.comp (pullbackRestrict ρ R) = ρ.comp (R.comap ρ).subtype := rfl

/-- When `ρ : W →+* κ` is surjective, `PaperLib.RingHom.pullbackRestrict ρ R` is surjective. -/
theorem pullbackRestrict_surjective {ρ : W →+* κ} (hρ : Function.Surjective ρ) (R : Subring κ) :
    Function.Surjective (pullbackRestrict ρ R) := fun r ↦
  let ⟨w, hw⟩ := hρ r.1
  ⟨⟨w, Subring.mem_comap.mpr (hw.symm ▸ r.2)⟩, Subtype.ext hw⟩

/-- Set-theoretic right-inverse lift `R → R.comap ρ` chosen from surjectivity of `ρ`. -/
@[expose]
noncomputable def pullbackRestrictLift {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (R : Subring κ) (r : R) : R.comap ρ :=
  ⟨(hρ r.1).choose, Subring.mem_comap.mpr ((hρ r.1).choose_spec.symm ▸ r.2)⟩

/-- Definitional unfolding of `PaperLib.RingHom.pullbackRestrictLift`. -/
theorem pullbackRestrictLift_def {ρ : W →+* κ} (hρ : Function.Surjective ρ) (R : Subring κ)
    (r : R) : pullbackRestrictLift hρ R r =
      ⟨(hρ r.1).choose, Subring.mem_comap.mpr ((hρ r.1).choose_spec.symm ▸ r.2)⟩ := rfl

@[simp, grind =] theorem map_coe_pullbackRestrictLift {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (R : Subring κ) (r : R) : ρ (pullbackRestrictLift hρ R r) = r := (hρ r.1).choose_spec

@[simp, grind =] theorem pullbackRestrict_pullbackRestrictLift {ρ : W →+* κ}
    (hρ : Function.Surjective ρ) (R : Subring κ) (r : R) :
    pullbackRestrict ρ R (pullbackRestrictLift hρ R r) = r :=
  Subtype.ext (hρ r.1).choose_spec

/-- Pullback maximal ideal `(IsLocalRing.maximalIdeal R).comap (pullbackRestrict ρ R)` in
`R.comap ρ` when `R : Subring κ` is local. -/
@[expose]
def pullbackMaximalIdeal (ρ : W →+* κ) (R : Subring κ) [_root_.IsLocalRing R] :
    Ideal (R.comap ρ) :=
  (_root_.IsLocalRing.maximalIdeal R).comap (pullbackRestrict ρ R)

/-- Definitional unfolding of `PaperLib.RingHom.pullbackMaximalIdeal`. -/
theorem pullbackMaximalIdeal_def (ρ : W →+* κ) (R : Subring κ) [_root_.IsLocalRing R] :
    pullbackMaximalIdeal ρ R =
      (_root_.IsLocalRing.maximalIdeal R).comap (pullbackRestrict ρ R) := rfl

@[simp, grind =] theorem mem_pullbackMaximalIdeal_iff {ρ : W →+* κ} {R : Subring κ}
    [_root_.IsLocalRing R] {x : R.comap ρ} :
    x ∈ pullbackMaximalIdeal ρ R ↔
      pullbackRestrict ρ R x ∈ _root_.IsLocalRing.maximalIdeal R := Iff.rfl

/-- Explicit ring isomorphism `((R.comap ρ) ⧸ PaperLib.RingHom.pullbackMaximalIdeal ρ R) ≃+*
(R ⧸ IsLocalRing.maximalIdeal R)` induced by `PaperLib.RingHom.pullbackRestrict ρ R` when `ρ` is
surjective. -/
noncomputable def pullbackMaximalQuotientEquiv {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (R : Subring κ) [_root_.IsLocalRing R] :
    ((R.comap ρ) ⧸ pullbackMaximalIdeal ρ R) ≃+* (R ⧸ _root_.IsLocalRing.maximalIdeal R) :=
  let φ : R.comap ρ →+* R ⧸ _root_.IsLocalRing.maximalIdeal R :=
    (Ideal.Quotient.mk (_root_.IsLocalRing.maximalIdeal R)).comp (pullbackRestrict ρ R)
  have hker_φ : _root_.RingHom.ker φ = pullbackMaximalIdeal ρ R := by
    ext x
    rw [_root_.RingHom.mem_ker, _root_.RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_pullbackMaximalIdeal_iff]
  have hsurj_φ : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp (pullbackRestrict_surjective hρ R)
  (Ideal.quotEquivOfEq hker_φ.symm).trans (_root_.RingHom.quotientKerEquivOfSurjective hsurj_φ)

/-- Definitional formula for `PaperLib.RingHom.pullbackMaximalQuotientEquiv` on `mk x`. -/
theorem pullbackMaximalQuotientEquiv_def {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (R : Subring κ) [_root_.IsLocalRing R] (x : R.comap ρ) :
    pullbackMaximalQuotientEquiv hρ R (Ideal.Quotient.mk (pullbackMaximalIdeal ρ R) x) =
      Ideal.Quotient.mk (_root_.IsLocalRing.maximalIdeal R) (pullbackRestrict ρ R x) := by rfl

@[simp, grind =] theorem pullbackMaximalQuotientEquiv_mk {ρ : W →+* κ}
    (hρ : Function.Surjective ρ) (R : Subring κ) [_root_.IsLocalRing R] (x : R.comap ρ) :
    pullbackMaximalQuotientEquiv hρ R (Ideal.Quotient.mk (pullbackMaximalIdeal ρ R) x) =
      Ideal.Quotient.mk (_root_.IsLocalRing.maximalIdeal R) (pullbackRestrict ρ R x) := by rfl

@[simp, grind =] theorem pullbackMaximalQuotientEquiv_symm_mk_restrict {ρ : W →+* κ}
    (hρ : Function.Surjective ρ) (R : Subring κ) [_root_.IsLocalRing R] (x : R.comap ρ) :
    (pullbackMaximalQuotientEquiv hρ R).symm
        (Ideal.Quotient.mk (_root_.IsLocalRing.maximalIdeal R) (pullbackRestrict ρ R x)) =
      Ideal.Quotient.mk (pullbackMaximalIdeal ρ R) x :=
  (pullbackMaximalQuotientEquiv hρ R).symm_apply_apply
    (Ideal.Quotient.mk (pullbackMaximalIdeal ρ R) x)

/-- Applying `(PaperLib.RingHom.pullbackMaximalQuotientEquiv ...).symm` to `mk r` returns the
class of `PaperLib.RingHom.pullbackRestrictLift hρ R r`. -/
theorem pullbackMaximalQuotientEquiv_symm_mk {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (R : Subring κ) [_root_.IsLocalRing R] (r : R) :
    (pullbackMaximalQuotientEquiv hρ R).symm
        (Ideal.Quotient.mk (_root_.IsLocalRing.maximalIdeal R) r) =
      Ideal.Quotient.mk (pullbackMaximalIdeal ρ R) (pullbackRestrictLift hρ R r) := by
  conv_lhs => rw [← pullbackRestrict_pullbackRestrictLift hρ R r]
  exact pullbackMaximalQuotientEquiv_symm_mk_restrict hρ R (pullbackRestrictLift hρ R r)

end RestrictMap

section ConductorEquiv

variable {W κ : Type*} [CommRing W] [_root_.IsLocalRing W] [CommRing κ]

/-- When `RingHom.ker ρ = IsLocalRing.maximalIdeal W`,
`RingHom.ker (PaperLib.RingHom.pullbackRestrict ρ R) =
PaperLib.RingHom.pullbackConductorIdeal ρ R`. -/
theorem ker_pullbackRestrict {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    _root_.RingHom.ker (pullbackRestrict ρ R) = pullbackConductorIdeal ρ R := by
  ext x
  rw [_root_.RingHom.mem_ker, Subtype.ext_iff, coe_pullbackRestrict_apply, ZeroMemClass.coe_zero,
    mem_pullbackConductorIdeal_iff_map_eq_zero hker]

/-- Explicit ring isomorphism
`((R.comap ρ) ⧸ PaperLib.RingHom.pullbackConductorIdeal ρ R) ≃+* R` induced by a surjective
homomorphism `ρ : W →+* κ` with `RingHom.ker ρ = IsLocalRing.maximalIdeal W`. -/
noncomputable def pullbackConductorQuotientEquiv {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    ((R.comap ρ) ⧸ pullbackConductorIdeal ρ R) ≃+* R where
  toFun := Ideal.Quotient.lift (pullbackConductorIdeal ρ R) (pullbackRestrict ρ R)
    fun _ hx ↦ _root_.RingHom.mem_ker.mp ((ker_pullbackRestrict hker R).symm ▸ hx)
  invFun r := Ideal.Quotient.mk (pullbackConductorIdeal ρ R) (pullbackRestrictLift hρ R r)
  left_inv q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.eq, ← ker_pullbackRestrict hker R,
      _root_.RingHom.mem_ker, map_sub, pullbackRestrict_pullbackRestrictLift, sub_self]
  right_inv r := by rw [Ideal.Quotient.lift_mk, pullbackRestrict_pullbackRestrictLift]
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional formula for `PaperLib.RingHom.pullbackConductorQuotientEquiv` via
`Ideal.Quotient.lift`. -/
theorem pullbackConductorQuotientEquiv_def {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    (q : (R.comap ρ) ⧸ pullbackConductorIdeal ρ R) :
    pullbackConductorQuotientEquiv hρ hker R q =
      Ideal.Quotient.lift (pullbackConductorIdeal ρ R) (pullbackRestrict ρ R)
        (fun _ hx ↦ _root_.RingHom.mem_ker.mp ((ker_pullbackRestrict hker R).symm ▸ hx)) q := by
  rfl

@[simp, grind =] theorem pullbackConductorQuotientEquiv_mk {ρ : W →+* κ}
    (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    (x : R.comap ρ) :
    pullbackConductorQuotientEquiv hρ hker R
        (Ideal.Quotient.mk (pullbackConductorIdeal ρ R) x) = pullbackRestrict ρ R x := by rfl

@[simp, grind =] theorem pullbackConductorQuotientEquiv_symm_apply {ρ : W →+* κ}
    (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) (r : R) :
    (pullbackConductorQuotientEquiv hρ hker R).symm r =
      Ideal.Quotient.mk (pullbackConductorIdeal ρ R) (pullbackRestrictLift hρ R r) := by rfl

/-- When `κ` is a domain and `RingHom.ker ρ = IsLocalRing.maximalIdeal W`,
`PaperLib.RingHom.pullbackConductorIdeal ρ R` is prime in `R.comap ρ`. -/
theorem isPrime_pullbackConductorIdeal [IsDomain κ] {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    (pullbackConductorIdeal ρ R).IsPrime := by
  rw [← ker_pullbackRestrict hker R]
  exact _root_.RingHom.ker_isPrime (pullbackRestrict ρ R)

end ConductorEquiv

end PaperLib.RingHom

/-! ### Uniformizer in the Pullback, Localization Away, and Prime Ideal Dichotomy -/

section UniformizerAndPrimes

variable {W κ : Type*} [CommRing W] [IsDomain W] [_root_.IsDiscreteValuationRing W] [CommRing κ]

namespace PaperLib.Irreducible

/-- Any uniformizer `π : W` (`Irreducible π`) of a DVR `W` belongs to `IsLocalRing.maximalIdeal W`,
hence defines a canonical nonzero element of `R.comap ρ` when `ker ρ = maximalIdeal W`. -/
@[expose]
def pullbackUniformizer {π : W} (hπ : Irreducible π) {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    R.comap ρ :=
  ⟨π, PaperLib.RingHom.mem_subring_comap_of_mem_maximalIdeal hker R
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)⟩

/-- Definitional unfolding of `PaperLib.Irreducible.pullbackUniformizer`. -/
theorem pullbackUniformizer_def {π : W} (hπ : Irreducible π) {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    pullbackUniformizer hπ hker R =
      ⟨π, PaperLib.RingHom.mem_subring_comap_of_mem_maximalIdeal hker R
        (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)⟩ := rfl

@[simp, grind =] theorem coe_pullbackUniformizer {π : W} (hπ : Irreducible π)
    {ρ : W →+* κ} (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W)
    (R : Subring κ) :
    ((pullbackUniformizer hπ hker R : R.comap ρ) : W) = π := rfl

/-- The pullback uniformizer `PaperLib.Irreducible.pullbackUniformizer hπ hker R` is nonzero in
`R.comap ρ`. -/
theorem pullbackUniformizer_ne_zero {π : W} (hπ : Irreducible π) {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    pullbackUniformizer hπ hker R ≠ 0 := fun h ↦ hπ.ne_zero (congrArg Subtype.val h)

/-- `PaperLib.Irreducible.pullbackUniformizer hπ hker R` lies in
`PaperLib.RingHom.pullbackConductorIdeal ρ R`. -/
theorem pullbackUniformizer_mem_pullbackConductorIdeal {π : W} (hπ : Irreducible π)
    {ρ : W →+* κ} (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W)
    (R : Subring κ) :
    pullbackUniformizer hπ hker R ∈ PaperLib.RingHom.pullbackConductorIdeal ρ R := by
  rw [PaperLib.RingHom.mem_pullbackConductorIdeal_iff, coe_pullbackUniformizer,
    hπ.maximalIdeal_eq]
  exact Ideal.mem_span_singleton_self π

/-- **Localization of the DVR pullback away from a uniformizer**: inside any fraction field `K` of
`W`, `K` is the localization of `R.comap ρ` away from
`PaperLib.Irreducible.pullbackUniformizer hπ hker R` (`T[1/π] = W[1/π] = Frac(W)`). -/
theorem isLocalizationAway_subring_comap {π : W} (hπ : Irreducible π) {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) (K : Type*)
    [Field K] [Algebra W K] [IsFractionRing W K] :
    IsLocalization.Away (pullbackUniformizer hπ hker R) K := by
  have _ : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  have halg_eq : ∀ t : R.comap ρ, algebraMap (R.comap ρ) K t = algebraMap W K t.1 := fun _ ↦ rfl
  refine IsLocalization.Away.mk (pullbackUniformizer hπ hker R) ?_ (fun s ↦ ?_) (fun a b hab ↦ ?_)
  · rw [halg_eq, coe_pullbackUniformizer]; exact IsLocalization.Away.algebraMap_isUnit π
  · obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj π s
    refine ⟨n + 1, ⟨π * w, PaperLib.RingHom.mem_subring_comap_of_mem_maximalIdeal hker R
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)⟩, ?_⟩
    rw [halg_eq, halg_eq, coe_pullbackUniformizer, pow_succ, ← mul_assoc, hw, ← map_mul, mul_comm]
  · exact ⟨0, Subtype.ext <| by
      rw [pow_zero, one_mul, one_mul]; exact IsFractionRing.injective W K hab⟩

end PaperLib.Irreducible

namespace PaperLib.IsDiscreteValuationRing

/-- **Prime ideal dichotomy in `R.comap ρ` (uniformizer-avoiding branch)**: if `P` is a prime ideal
of `R.comap ρ` not containing `PaperLib.Irreducible.pullbackUniformizer hπ hker R`, then
`P = ⊥`. -/
theorem eq_bot_of_isPrime_of_pullbackUniformizer_notMem {π : W} (hπ : Irreducible π)
    {ρ : W →+* κ} (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W)
    {R : Subring κ} {P : Ideal (R.comap ρ)} [P.IsPrime]
    (hπP : PaperLib.Irreducible.pullbackUniformizer hπ hker R ∉ P) : P = ⊥ := by
  by_contra hP0
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨n, u, hu⟩ :=
    _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (fun h ↦ ha0 (Subtype.ext h)) hπ
  let c : R.comap ρ :=
    ⟨π * ↑(u⁻¹), PaperLib.RingHom.mem_subring_comap_of_mem_maximalIdeal hker R
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨↑(u⁻¹), rfl⟩)⟩
  have hpow : (PaperLib.Irreducible.pullbackUniformizer hπ hker R) ^ (n + 1) = c * a :=
    Subtype.ext <| by
      change π ^ (n + 1) = π * ↑(u⁻¹) * (a : W)
      rw [hu, pow_succ']
      calc π * π ^ n = (↑(u⁻¹) * (u : W)) * π * π ^ n := by rw [Units.inv_mul, one_mul]
        _ = π * ↑(u⁻¹) * (↑u * π ^ n) := by ring
  exact hπP (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› (n + 1) (hpow ▸ P.mul_mem_left c haP))

/-- **Prime ideal dichotomy in `R.comap ρ` (uniformizer-containing branch)**: if `P` is a prime
ideal of `R.comap ρ` containing `PaperLib.Irreducible.pullbackUniformizer hπ hker R`, then
`PaperLib.RingHom.pullbackConductorIdeal ρ R ≤ P`. -/
theorem pullbackConductorIdeal_le_of_isPrime_of_mem {π : W} (hπ : Irreducible π)
    {ρ : W →+* κ} (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W)
    {R : Subring κ} {P : Ideal (R.comap ρ)} [P.IsPrime]
    (hπP : PaperLib.Irreducible.pullbackUniformizer hπ hker R ∈ P) :
    PaperLib.RingHom.pullbackConductorIdeal ρ R ≤ P := fun z hz ↦ by
  obtain ⟨w, hw⟩ :=
    Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hz : (z : W) ∈ Ideal.span {π})
  let d : R.comap ρ := ⟨π * w ^ 2, PaperLib.RingHom.mem_subring_comap_of_mem_maximalIdeal hker R
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨w ^ 2, rfl⟩)⟩
  have hsq : z ^ 2 = PaperLib.Irreducible.pullbackUniformizer hπ hker R * d := Subtype.ext <| by
    change (z : W) ^ 2 = π * (π * w ^ 2); rw [hw]; ring
  exact Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› 2 (hsq ▸ P.mul_mem_right d hπP)

end PaperLib.IsDiscreteValuationRing

end UniformizerAndPrimes

/-! ### 2. Local Pullback Structure and Two-Dimensional Prime Spectrum -/

namespace PaperLib.RingHom

section LocalPullback

variable {W κ : Type*} [CommRing W] [_root_.IsLocalRing W] [Field κ]

/-- When `RingHom.ker ρ = IsLocalRing.maximalIdeal W`,
`PaperLib.RingHom.pullbackConductorIdeal ρ R` is contained in
`PaperLib.RingHom.pullbackMaximalIdeal ρ R`. -/
theorem pullbackConductorIdeal_le_pullbackMaximalIdeal {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] :
    pullbackConductorIdeal ρ R ≤ pullbackMaximalIdeal ρ R := fun x hx ↦ by
  rw [mem_pullbackMaximalIdeal_iff,
    _root_.RingHom.mem_ker.mp ((ker_pullbackRestrict hker R).symm ▸ hx)]
  exact (_root_.IsLocalRing.maximalIdeal R).zero_mem

/-- **Unit reflection on a local pullback subring**: when `RingHom.ker ρ =
IsLocalRing.maximalIdeal W` for `ρ : W →+* κ` into a field `κ`, an element `x : R.comap ρ` is a
unit in `R.comap ρ` if and only if `PaperLib.RingHom.pullbackRestrict ρ R x` is a unit in `R`. -/
theorem isUnit_subring_comap_iff {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    {x : R.comap ρ} :
    IsUnit x ↔ IsUnit (pullbackRestrict ρ R x) := by
  refine ⟨fun hx ↦ hx.map (pullbackRestrict ρ R), fun ⟨u, hu⟩ ↦ ?_⟩
  have hρx_ne : ρ x ≠ 0 := fun h0 ↦ u.ne_zero (hu.trans (Subtype.ext h0))
  have hx_not_mem : (x : W) ∉ _root_.IsLocalRing.maximalIdeal W := by
    rwa [← hker, _root_.RingHom.mem_ker]
  rw [_root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx_not_mem
  obtain ⟨v, hv⟩ := hx_not_mem
  have hv_inv_mem : (↑(v⁻¹) : W) ∈ R.comap ρ := by
    rw [Subring.mem_comap]
    have hmul : ρ (x : W) * ρ (↑(v⁻¹) : W) = 1 := by
      rw [← map_mul, ← hv, Units.mul_inv, map_one]
    have hmulR : ρ (x : W) * (↑(u⁻¹) : R).1 = 1 := by
      have hux : (u : R).1 = ρ (x : W) := congrArg Subtype.val hu
      rw [← hux]; exact_mod_cast u.mul_inv
    rw [mul_left_cancel₀ hρx_ne (hmul.trans hmulR.symm)]
    exact (↑(u⁻¹) : R).2
  refine ⟨⟨x, ⟨↑(v⁻¹), hv_inv_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change (x : W) * ↑(v⁻¹) = 1; rw [← hv, Units.mul_inv]
  · change (↑(v⁻¹) : W) * (x : W) = 1; rw [← hv, Units.inv_mul]

/-- **Locality of `R.comap ρ`**: if `W` is local, `ρ : W →+* κ` into a field `κ` has kernel
`IsLocalRing.maximalIdeal W`, and `R : Subring κ` is local, then `R.comap ρ` is a local ring. -/
theorem isLocalRing_subring_comap {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] :
    _root_.IsLocalRing (R.comap ρ) :=
  _root_.IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    rw [isUnit_subring_comap_iff hker, isUnit_subring_comap_iff hker, map_sub, map_one]
    exact _root_.IsLocalRing.isUnit_or_isUnit_one_sub_self (pullbackRestrict ρ R x)

/-- When `R` is local and `RingHom.ker ρ = IsLocalRing.maximalIdeal W`, the unique maximal ideal of
`R.comap ρ` (equipped with `PaperLib.RingHom.isLocalRing_subring_comap hker R`) equals
`PaperLib.RingHom.pullbackMaximalIdeal ρ R`. -/
theorem maximalIdeal_subring_comap {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] :
    @_root_.IsLocalRing.maximalIdeal (R.comap ρ) _ (isLocalRing_subring_comap hker R) =
      pullbackMaximalIdeal ρ R := by
  let _ : _root_.IsLocalRing (R.comap ρ) := isLocalRing_subring_comap hker R
  ext x
  rw [_root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_subring_comap_iff hker,
    ← mem_nonunits_iff, ← _root_.IsLocalRing.mem_maximalIdeal, mem_pullbackMaximalIdeal_iff]

/-- When `R` is local and `ker ρ = maximalIdeal W`, `PaperLib.RingHom.pullbackMaximalIdeal ρ R` is
maximal. -/
theorem isMaximal_pullbackMaximalIdeal {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] :
    (pullbackMaximalIdeal ρ R).IsMaximal := by
  let _ : _root_.IsLocalRing (R.comap ρ) := isLocalRing_subring_comap hker R
  rw [← maximalIdeal_subring_comap hker R]
  exact _root_.IsLocalRing.maximalIdeal.isMaximal (R.comap ρ)

/-- When `R` is local and `ker ρ = maximalIdeal W`, `PaperLib.RingHom.pullbackMaximalIdeal ρ R` is
prime. -/
theorem isPrime_pullbackMaximalIdeal {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] :
    (pullbackMaximalIdeal ρ R).IsPrime := (isMaximal_pullbackMaximalIdeal hker R).isPrime

/-- **Residue field isomorphism for a local pullback subring**: when `ρ : W →+* κ` is surjective
with kernel `IsLocalRing.maximalIdeal W` and `R : Subring κ` is local, `IsLocalRing.ResidueField
(R.comap ρ)` (with `PaperLib.RingHom.isLocalRing_subring_comap hker R`) is isomorphic to
`IsLocalRing.ResidueField R`. -/
noncomputable def pullbackSubringResidueFieldEquiv {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] :
    @_root_.IsLocalRing.ResidueField (R.comap ρ) _ (isLocalRing_subring_comap hker R) ≃+*
      _root_.IsLocalRing.ResidueField R := by
  let _ : _root_.IsLocalRing (R.comap ρ) := isLocalRing_subring_comap hker R
  have _ : IsLocalHom (pullbackRestrict ρ R) :=
    ⟨fun _ hx ↦ (isUnit_subring_comap_iff hker).mpr hx⟩
  exact RingEquiv.ofBijective (_root_.IsLocalRing.ResidueField.map (pullbackRestrict ρ R))
    ⟨_root_.RingHom.injective (_root_.IsLocalRing.ResidueField.map (pullbackRestrict ρ R)),
      fun y ↦ by
        obtain ⟨r, rfl⟩ := _root_.IsLocalRing.residue_surjective y
        obtain ⟨x, rfl⟩ := pullbackRestrict_surjective hρ R r
        exact ⟨_root_.IsLocalRing.residue (R.comap ρ) x,
          _root_.IsLocalRing.ResidueField.map_residue (pullbackRestrict ρ R) x⟩⟩

@[simp, grind =] theorem pullbackSubringResidueFieldEquiv_residue {ρ : W →+* κ}
    (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] (x : R.comap ρ) :
    pullbackSubringResidueFieldEquiv hρ hker R
        (@_root_.IsLocalRing.residue (R.comap ρ) _ (isLocalRing_subring_comap hker R) x) =
      _root_.IsLocalRing.residue R (pullbackRestrict ρ R x) := by rfl

@[simp, grind =] theorem pullbackSubringResidueFieldEquiv_symm_residue {ρ : W →+* κ}
    (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [_root_.IsLocalRing R] (r : R) :
    (pullbackSubringResidueFieldEquiv hρ hker R).symm (_root_.IsLocalRing.residue R r) =
      @_root_.IsLocalRing.residue (R.comap ρ) _ (isLocalRing_subring_comap hker R)
        (pullbackRestrictLift hρ R r) := by
  conv_lhs => rw [← pullbackRestrict_pullbackRestrictLift hρ R r]
  exact (pullbackSubringResidueFieldEquiv hρ hker R).symm_apply_apply
    (@_root_.IsLocalRing.residue (R.comap ρ) _ (isLocalRing_subring_comap hker R)
      (pullbackRestrictLift hρ R r))

end LocalPullback

end PaperLib.RingHom

/-! ### Two-Dimensional Prime Spectrum Over a One-Dimensional Local Subring -/

namespace PaperLib.IsDiscreteValuationRing

section TwoDimensionalSpectrum

variable {W κ : Type*} [CommRing W] [IsDomain W] [_root_.IsDiscreteValuationRing W] [Field κ]

/-- Over a DVR `W`, `(⊥ : Ideal (R.comap ρ)) < PaperLib.RingHom.pullbackConductorIdeal ρ R`
strictly whenever `RingHom.ker ρ = IsLocalRing.maximalIdeal W`. -/
theorem bot_lt_pullbackConductorIdeal {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ) :
    (⊥ : Ideal (R.comap ρ)) < PaperLib.RingHom.pullbackConductorIdeal ρ R := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible W
  exact bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨PaperLib.Irreducible.pullbackUniformizer hπ hker R,
      PaperLib.Irreducible.pullbackUniformizer_mem_pullbackConductorIdeal hπ hker R,
      PaperLib.Irreducible.pullbackUniformizer_ne_zero hπ hker R⟩)

/-- When `ρ : W →+* κ` is surjective with kernel `IsLocalRing.maximalIdeal W` and `R : Subring κ`
is local with `IsLocalRing.maximalIdeal R ≠ ⊥`, one has the strict inclusion
`PaperLib.RingHom.pullbackConductorIdeal ρ R < PaperLib.RingHom.pullbackMaximalIdeal ρ R`. -/
theorem pullbackConductorIdeal_lt_pullbackMaximalIdeal {ρ : W →+* κ}
    (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    [_root_.IsLocalRing R] (hM : _root_.IsLocalRing.maximalIdeal R ≠ ⊥) :
    PaperLib.RingHom.pullbackConductorIdeal ρ R < PaperLib.RingHom.pullbackMaximalIdeal ρ R := by
  refine lt_of_le_of_ne
    (PaperLib.RingHom.pullbackConductorIdeal_le_pullbackMaximalIdeal hker R) fun hEq ↦ ?_
  obtain ⟨r, hrM, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  obtain ⟨x, hx⟩ := PaperLib.RingHom.pullbackRestrict_surjective hρ R r
  have hxN : x ∈ PaperLib.RingHom.pullbackMaximalIdeal ρ R := by
    rw [PaperLib.RingHom.mem_pullbackMaximalIdeal_iff, hx]; exact hrM
  rw [← hEq, ← PaperLib.RingHom.ker_pullbackRestrict hker R, _root_.RingHom.mem_ker, hx] at hxN
  exact hr0 hxN

/-- **Three-prime classification over a one-dimensional local domain**: if `ρ : W →+* κ` is
surjective with kernel `IsLocalRing.maximalIdeal W` and `R : Subring κ` is local with every prime
ideal equal to `⊥` or `IsLocalRing.maximalIdeal R`, then every prime ideal `P` of `R.comap ρ`
satisfies `P = ⊥ ∨ P = PaperLib.RingHom.pullbackConductorIdeal ρ R ∨
P = PaperLib.RingHom.pullbackMaximalIdeal ρ R`. -/
theorem eq_bot_or_eq_pullbackConductorIdeal_or_eq_pullbackMaximalIdeal {ρ : W →+* κ}
    (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    [_root_.IsLocalRing R]
    (hspec : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal R)
    (P : Ideal (R.comap ρ)) [P.IsPrime] :
    P = ⊥ ∨ P = PaperLib.RingHom.pullbackConductorIdeal ρ R ∨
      P = PaperLib.RingHom.pullbackMaximalIdeal ρ R := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible W
  by_cases hπP : PaperLib.Irreducible.pullbackUniformizer hπ hker R ∈ P
  · have hle : _root_.RingHom.ker (PaperLib.RingHom.pullbackRestrict ρ R) ≤ P := by
      rw [PaperLib.RingHom.ker_pullbackRestrict hker R]
      exact pullbackConductorIdeal_le_of_isPrime_of_mem hπ hker hπP
    have hsurj := PaperLib.RingHom.pullbackRestrict_surjective hρ R
    have hQprime : (P.map (PaperLib.RingHom.pullbackRestrict ρ R)).IsPrime :=
      Ideal.map_isPrime_of_surjective hsurj hle
    have hcomap :
        (P.map (PaperLib.RingHom.pullbackRestrict ρ R)).comap
          (PaperLib.RingHom.pullbackRestrict ρ R) = P := by
      rw [Ideal.comap_map_of_surjective _ hsurj, ← _root_.RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr hle]
    rcases hspec (P.map (PaperLib.RingHom.pullbackRestrict ρ R)) hQprime with hbot | hmax
    · exact Or.inr (Or.inl <| by
        rw [← hcomap, hbot, ← _root_.RingHom.ker_eq_comap_bot,
          PaperLib.RingHom.ker_pullbackRestrict hker R])
    · exact Or.inr (Or.inr <| by
        rw [← hcomap, hmax, PaperLib.RingHom.pullbackMaximalIdeal_def])
  · exact Or.inl (eq_bot_of_isPrime_of_pullbackUniformizer_notMem hπ hker hπP)

/-- Under the hypotheses of
`PaperLib.IsDiscreteValuationRing.eq_bot_or_eq_pullbackConductorIdeal_or_eq_pullbackMaximalIdeal`,
the prime spectrum `PrimeSpectrum (R.comap ρ)` consists of `⊥`, `pullbackConductorIdeal`, and
`pullbackMaximalIdeal`. -/
theorem primeSpectrum_subring_comap_univ {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    [_root_.IsLocalRing R]
    (hspec : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal R) :
    (Set.univ : Set (PrimeSpectrum (R.comap ρ))) =
      {⊥, ⟨PaperLib.RingHom.pullbackConductorIdeal ρ R,
          PaperLib.RingHom.isPrime_pullbackConductorIdeal hker R⟩,
        ⟨PaperLib.RingHom.pullbackMaximalIdeal ρ R,
          PaperLib.RingHom.isPrime_pullbackMaximalIdeal hker R⟩} := by
  ext p
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, PrimeSpectrum.ext_iff,
    true_iff]
  exact eq_bot_or_eq_pullbackConductorIdeal_or_eq_pullbackMaximalIdeal hρ hker hspec p.asIdeal

/-- **Krull dimension `2` of the DVR pullback over a one-dimensional local subring**: when
`R : Subring κ` is local with `IsLocalRing.maximalIdeal R ≠ ⊥` and `Spec(R) = {⊥, maximalIdeal R}`,
the pullback `R.comap ρ` has `ringKrullDim (R.comap ρ) = 2`. -/
theorem ringKrullDim_subring_comap_eq_two {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    [_root_.IsLocalRing R] (hM : _root_.IsLocalRing.maximalIdeal R ≠ ⊥)
    (hspec : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal R) :
    ringKrullDim (R.comap ρ) = 2 := by
  classical
  let p₀ : PrimeSpectrum (R.comap ρ) := ⊥
  let p₁ : PrimeSpectrum (R.comap ρ) :=
    ⟨PaperLib.RingHom.pullbackConductorIdeal ρ R,
      PaperLib.RingHom.isPrime_pullbackConductorIdeal hker R⟩
  let p₂ : PrimeSpectrum (R.comap ρ) :=
    ⟨PaperLib.RingHom.pullbackMaximalIdeal ρ R,
      PaperLib.RingHom.isPrime_pullbackMaximalIdeal hker R⟩
  refine le_antisymm (by
    rw [ringKrullDim, Order.krullDim]; refine iSup_le fun s ↦ ?_
    let S : Finset (PrimeSpectrum (R.comap ρ)) := {p₀, p₁, p₂}
    have hmem (i : Fin (s.length + 1)) : s i ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, PrimeSpectrum.ext_iff]
      exact eq_bot_or_eq_pullbackConductorIdeal_or_eq_pullbackMaximalIdeal hρ hker hspec
        (s i).asIdeal
    have hcard := Fintype.card_le_of_injective
      (fun i : Fin (s.length + 1) ↦ (⟨s i, hmem i⟩ : {q : PrimeSpectrum (R.comap ρ) // q ∈ S}))
      fun i j hij ↦ s.strictMono.injective (congrArg Subtype.val hij)
    have hS : Fintype.card {q : PrimeSpectrum (R.comap ρ) // q ∈ S} ≤ 3 := by
      rw [Fintype.card_coe]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    have hcard_le : s.length + 1 ≤ 3 := by
      simpa only [Fintype.card_fin] using hcard.trans hS
    exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_of_succ_le_succ hcard_le))) ?_
  let chain : LTSeries (PrimeSpectrum (R.comap ρ)) :=
    ⟨2, ![p₀, p₁, p₂], fun i ↦ by
      fin_cases i
      · exact bot_lt_pullbackConductorIdeal hker R
      · exact pullbackConductorIdeal_lt_pullbackMaximalIdeal hρ hker hM⟩
  exact Order.LTSeries.length_le_krullDim chain

end TwoDimensionalSpectrum

/-! ### 3. Characteristic-Free Strong Finite Type Ascent -/

section SFTAscent

variable {W κ : Type*} [CommRing W] [IsDomain W] [_root_.IsDiscreteValuationRing W] [Field κ]

/-- **Minimal-valuation square absorption in the conductor ideal**: for any nonzero ideal `J` of
`R.comap ρ` satisfying `J ≤ PaperLib.RingHom.pullbackConductorIdeal ρ R` (where
`RingHom.ker ρ = IsLocalRing.maximalIdeal W`), there exists a nonzero element `a ∈ J` such that
`x ^ 2 ∈ Ideal.span {a}` for every `x ∈ J`. -/
theorem exists_mem_ne_zero_sq_mem_span_of_le_pullbackConductorIdeal {ρ : W →+* κ}
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) {R : Subring κ}
    {J : Ideal (R.comap ρ)} (hJ0 : J ≠ ⊥)
    (hJle : J ≤ PaperLib.RingHom.pullbackConductorIdeal ρ R) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ x ∈ J, x ^ 2 ∈ Ideal.span {a} := by
  classical
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨a₀, ha₀J, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  have hex : ∃ n : ℕ, ∃ a ∈ J, a ≠ 0 ∧ _root_.IsDiscreteValuationRing.addVal W (a : W) = n := by
    obtain ⟨n₀, u₀, hu₀⟩ :=
      _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (fun h ↦ ha₀0 (Subtype.ext h)) hπ
    exact ⟨n₀, a₀, ha₀J, ha₀0, _root_.IsDiscreteValuationRing.addVal_def (a₀ : W) u₀ hπ n₀ hu₀⟩
  let n_min : ℕ := Nat.find hex
  obtain ⟨a, haJ, ha0, hval_a⟩ := Nat.find_spec hex
  have ha_mem_max : (a : W) ∈ _root_.IsLocalRing.maximalIdeal W := hJle haJ
  have hn_pos : 1 ≤ n_min := by
    have ha_pow : (a : W) ∈ _root_.IsLocalRing.maximalIdeal W ^ 1 := by
      simpa only [pow_one] using ha_mem_max
    have h1 : (1 : ℕ∞) ≤ _root_.IsDiscreteValuationRing.addVal W (a : W) := by
      simpa only [Nat.cast_one] using
        (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal (n := 1)).mp ha_pow
    rw [hval_a] at h1; exact_mod_cast h1
  refine ⟨a, haJ, ha0, fun x hxJ ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_pow (by omega)]; exact (Ideal.span {a}).zero_mem
  obtain ⟨m, u, hu⟩ :=
    _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (fun h ↦ hx0 (Subtype.ext h)) hπ
  have hval_x : _root_.IsDiscreteValuationRing.addVal W (x : W) = m :=
    _root_.IsDiscreteValuationRing.addVal_def (x : W) u hπ m hu
  have hmin_le : n_min ≤ m := Nat.find_min' hex ⟨x, hxJ, hx0, hval_x⟩
  have hdvd : (a : W) * π ∣ ((x ^ 2 : R.comap ρ) : W) := by
    rw [← _root_.IsDiscreteValuationRing.addVal_le_iff_dvd,
      _root_.IsDiscreteValuationRing.addVal_mul, hval_a,
      _root_.IsDiscreteValuationRing.addVal_uniformizer hπ, Subring.coe_pow,
      _root_.IsDiscreteValuationRing.addVal_pow, hval_x]
    change ((n_min : ℕ∞) + 1) ≤ 2 • (m : ℕ∞)
    rw [nsmul_eq_mul]; exact_mod_cast (by omega : n_min + 1 ≤ 2 * m)
  obtain ⟨w, hw⟩ := hdvd
  let t : R.comap ρ := ⟨π * w, PaperLib.RingHom.mem_subring_comap_of_mem_maximalIdeal hker R
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)⟩
  have hx_eq : x ^ 2 = a * t := Subtype.ext <| by
    change ((x ^ 2 : R.comap ρ) : W) = (a : W) * (π * w); rw [hw, mul_assoc]
  exact hx_eq ▸ Ideal.mem_span_singleton.mpr ⟨t, rfl⟩

/-- **Characteristic-free SFT ascent along DVR residue-field pullbacks**: if `W` is a discrete
valuation ring, `ρ : W →+* κ` is a surjective ring homomorphism onto a field `κ` with
`RingHom.ker ρ = IsLocalRing.maximalIdeal W`, and `R : Subring κ` is an SFT ring
(`PaperLib.Ring.IsSFT R`), then the pullback subring `R.comap ρ` is an SFT ring
(`PaperLib.Ring.IsSFT (R.comap ρ)`). -/
theorem isSFT_subring_comap {ρ : W →+* κ} (hρ : Function.Surjective ρ)
    (hker : _root_.RingHom.ker ρ = _root_.IsLocalRing.maximalIdeal W) (R : Subring κ)
    [hR : PaperLib.Ring.IsSFT R] :
    PaperLib.Ring.IsSFT (R.comap ρ) where
  isSFT_ideal I := by
    classical
    by_cases hI0 : I = ⊥
    · rw [hI0]; exact PaperLib.Ideal.isSFT_bot
    by_cases hIle : I ≤ PaperLib.RingHom.pullbackConductorIdeal ρ R
    · obtain ⟨a, haI, _, hsq⟩ :=
        exists_mem_ne_zero_sq_mem_span_of_le_pullbackConductorIdeal hker hI0 hIle
      exact ⟨Ideal.span {a}, Submodule.fg_span_singleton a,
        (Ideal.span_singleton_le_iff_mem I).mpr haI, 2, by omega, hsq⟩
    · obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible W
      have hex_not : ∃ x₀ ∈ I, x₀ ∉ PaperLib.RingHom.pullbackConductorIdeal ρ R := by
        by_contra! hall; exact hIle hall
      obtain ⟨x₀, hx₀I, hx₀_not⟩ := hex_not
      have hx₀_ne : x₀ ≠ 0 :=
        fun h0 ↦ hx₀_not (h0 ▸ (PaperLib.RingHom.pullbackConductorIdeal ρ R).zero_mem)
      let πT : R.comap ρ := PaperLib.Irreducible.pullbackUniformizer hπ hker R
      have hJ_ne_bot : I ⊓ PaperLib.RingHom.pullbackConductorIdeal ρ R ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨πT * x₀, ⟨I.mul_mem_left πT hx₀I,
          (PaperLib.RingHom.pullbackConductorIdeal ρ R).mul_mem_right x₀
            (PaperLib.Irreducible.pullbackUniformizer_mem_pullbackConductorIdeal hπ hker R)⟩,
          mul_ne_zero (PaperLib.Irreducible.pullbackUniformizer_ne_zero hπ hker R) hx₀_ne⟩
      obtain ⟨a, ⟨haI, _⟩, _, hsq⟩ :=
        exists_mem_ne_zero_sq_mem_span_of_le_pullbackConductorIdeal hker hJ_ne_bot inf_le_right
      have hsurj := PaperLib.RingHom.pullbackRestrict_surjective hρ R
      obtain ⟨B_R, ⟨s, hs⟩, hBR_le, e, he, hpow_R⟩ :=
        hR.isSFT_ideal (I.map (PaperLib.RingHom.pullbackRestrict ρ R))
      have hlift_gen (β : s) : ∃ b ∈ I, PaperLib.RingHom.pullbackRestrict ρ R b = β.1 :=
        (Ideal.mem_map_iff_of_surjective _ hsurj).mp (hBR_le (hs ▸ Ideal.subset_span β.2))
      choose b hbI hb_eq using hlift_gen
      let B₀ : Ideal (R.comap ρ) :=
        Ideal.span ((s.attach.image b : Finset (R.comap ρ)) : Set _)
      have hB₀_le : B₀ ≤ I := Ideal.span_le.mpr fun y hy ↦ by
        obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact hbI β
      have hmap_B₀ : B₀.map (PaperLib.RingHom.pullbackRestrict ρ R) = B_R := by
        rw [← hs]; dsimp only [B₀]; rw [Ideal.map_span]; congr 1; ext r
        refine ⟨?_, fun hr ↦ ⟨b ⟨r, hr⟩,
          Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_attach s ⟨r, hr⟩)),
          hb_eq ⟨r, hr⟩⟩⟩
        rintro ⟨t, ht, rfl⟩
        obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
        rw [hb_eq β]; exact β.2
      refine ⟨B₀ ⊔ Ideal.span {a},
        Submodule.FG.sup ⟨s.attach.image b, rfl⟩ (Submodule.fg_span_singleton a),
        sup_le hB₀_le ((Ideal.span_singleton_le_iff_mem I).mpr haI), 2 * e, by omega,
        fun x hxI ↦ ?_⟩
      have hx_pow_mem :
          (PaperLib.RingHom.pullbackRestrict ρ R x) ^ e ∈
            B₀.map (PaperLib.RingHom.pullbackRestrict ρ R) := by
        rw [hmap_B₀]
        exact hpow_R (PaperLib.RingHom.pullbackRestrict ρ R x) (Ideal.mem_map_of_mem _ hxI)
      obtain ⟨y, hyB₀, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hx_pow_mem
      let z : R.comap ρ := x ^ e - y
      have hzI : z ∈ I := I.sub_mem (I.pow_mem_of_mem hxI e (by omega)) (hB₀_le hyB₀)
      have hz_cond : z ∈ PaperLib.RingHom.pullbackConductorIdeal ρ R := by
        rw [← PaperLib.RingHom.ker_pullbackRestrict hker R, _root_.RingHom.mem_ker]
        dsimp only [z]; rw [map_sub, map_pow, hy_eq, sub_self]
      have hident : x ^ (2 * e) = y * (y + 2 * z) + z ^ 2 := by
        calc x ^ (2 * e) = (x ^ e) ^ 2 := by rw [mul_comm, pow_mul]
          _ = (y + z) ^ 2 := by dsimp only [z]; ring_nf
          _ = y * (y + 2 * z) + z ^ 2 := by ring
      rw [hident]
      exact Submodule.add_mem_sup (B₀.mul_mem_right (y + 2 * z) hyB₀) (hsq z ⟨hzI, hz_cond⟩)

end SFTAscent

end PaperLib.IsDiscreteValuationRing

/-! ### Specializations to `IsLocalRing.residuePullbackSubring` -/

namespace PaperLib.IsLocalRing

section ResiduePullbackLocal

variable {W : Type*} [CommRing W] [_root_.IsLocalRing W]

/-- Conductor ideal `𝔪_W` inside `IsLocalRing.residuePullbackSubring R`. -/
@[expose]
noncomputable def residuePullbackConductorIdeal (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    Ideal (_root_.IsLocalRing.residuePullbackSubring R) :=
  (_root_.IsLocalRing.maximalIdeal W).comap (_root_.IsLocalRing.residuePullbackSubring R).subtype

/-- Definitional unfolding of `PaperLib.IsLocalRing.residuePullbackConductorIdeal`. -/
theorem residuePullbackConductorIdeal_def (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    residuePullbackConductorIdeal R =
      (_root_.IsLocalRing.maximalIdeal W).comap
        (_root_.IsLocalRing.residuePullbackSubring R).subtype :=
  rfl

@[simp, grind =] theorem mem_residuePullbackConductorIdeal_iff
    {R : Subring (_root_.IsLocalRing.ResidueField W)}
    {x : _root_.IsLocalRing.residuePullbackSubring R} :
    x ∈ residuePullbackConductorIdeal R ↔ (x : W) ∈ _root_.IsLocalRing.maximalIdeal W := Iff.rfl

/-- Canonical surjective restriction `residuePullbackSubring R →+* R` of
`IsLocalRing.residue W`. -/
@[expose]
noncomputable def residuePullbackRestrict (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    _root_.IsLocalRing.residuePullbackSubring R →+* R :=
  ((_root_.IsLocalRing.residue W).comp
      (_root_.IsLocalRing.residuePullbackSubring R).subtype).codRestrict R
    fun x ↦ _root_.IsLocalRing.mem_residuePullbackSubring_iff.mp x.2

/-- Definitional unfolding of `PaperLib.IsLocalRing.residuePullbackRestrict`. -/
theorem residuePullbackRestrict_def (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    residuePullbackRestrict R =
      ((_root_.IsLocalRing.residue W).comp
          (_root_.IsLocalRing.residuePullbackSubring R).subtype).codRestrict R
        fun x ↦ _root_.IsLocalRing.mem_residuePullbackSubring_iff.mp x.2 := rfl

@[simp, grind =] theorem coe_residuePullbackRestrict_apply
    (R : Subring (_root_.IsLocalRing.ResidueField W))
    (x : _root_.IsLocalRing.residuePullbackSubring R) :
    (residuePullbackRestrict R x : _root_.IsLocalRing.ResidueField W) =
      _root_.IsLocalRing.residue W x := rfl

/-- `PaperLib.IsLocalRing.residuePullbackRestrict R` is surjective. -/
theorem residuePullbackRestrict_surjective (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    Function.Surjective (residuePullbackRestrict R) := fun r ↦
  let ⟨w, hw⟩ := _root_.IsLocalRing.residue_surjective r.1
  ⟨⟨w, _root_.IsLocalRing.mem_residuePullbackSubring_iff.mpr (hw.symm ▸ r.2)⟩, Subtype.ext hw⟩

/-- Set-theoretic right-inverse lift `R → residuePullbackSubring R` chosen from
`IsLocalRing.residue_surjective`. -/
@[expose]
noncomputable def residuePullbackRestrictLift (R : Subring (_root_.IsLocalRing.ResidueField W))
    (r : R) :
    _root_.IsLocalRing.residuePullbackSubring R :=
  ⟨(_root_.IsLocalRing.residue_surjective r.1).choose,
    _root_.IsLocalRing.mem_residuePullbackSubring_iff.mpr
      ((_root_.IsLocalRing.residue_surjective r.1).choose_spec.symm ▸ r.2)⟩

/-- Definitional unfolding of `PaperLib.IsLocalRing.residuePullbackRestrictLift`. -/
theorem residuePullbackRestrictLift_def (R : Subring (_root_.IsLocalRing.ResidueField W)) (r : R) :
    residuePullbackRestrictLift R r =
      ⟨(_root_.IsLocalRing.residue_surjective r.1).choose,
        _root_.IsLocalRing.mem_residuePullbackSubring_iff.mpr
          ((_root_.IsLocalRing.residue_surjective r.1).choose_spec.symm ▸ r.2)⟩ := rfl

@[simp, grind =] theorem residuePullbackRestrict_residuePullbackRestrictLift
    (R : Subring (_root_.IsLocalRing.ResidueField W)) (r : R) :
    residuePullbackRestrict R (residuePullbackRestrictLift R r) = r :=
  Subtype.ext (_root_.IsLocalRing.residue_surjective r.1).choose_spec

@[simp] theorem ker_residuePullbackRestrict (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    _root_.RingHom.ker (residuePullbackRestrict R) = residuePullbackConductorIdeal R := by
  ext x
  rw [_root_.RingHom.mem_ker, Subtype.ext_iff, coe_residuePullbackRestrict_apply,
    ZeroMemClass.coe_zero, _root_.IsLocalRing.residue_eq_zero_iff,
    mem_residuePullbackConductorIdeal_iff]

/-- `PaperLib.IsLocalRing.residuePullbackConductorIdeal R` is prime in
`IsLocalRing.residuePullbackSubring R`. -/
instance isPrime_residuePullbackConductorIdeal (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    (residuePullbackConductorIdeal R).IsPrime := by
  rw [← ker_residuePullbackRestrict R]
  exact _root_.RingHom.ker_isPrime (residuePullbackRestrict R)

/-- Explicit ring isomorphism
`(residuePullbackSubring R ⧸ PaperLib.IsLocalRing.residuePullbackConductorIdeal R) ≃+* R`. -/
noncomputable def residuePullbackConductorQuotientEquiv
    (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    (_root_.IsLocalRing.residuePullbackSubring R ⧸ residuePullbackConductorIdeal R) ≃+* R where
  toFun := Ideal.Quotient.lift (residuePullbackConductorIdeal R) (residuePullbackRestrict R)
    fun _ hx ↦ _root_.RingHom.mem_ker.mp ((ker_residuePullbackRestrict R).symm ▸ hx)
  invFun r := Ideal.Quotient.mk (residuePullbackConductorIdeal R) (residuePullbackRestrictLift R r)
  left_inv q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.eq, ← ker_residuePullbackRestrict R,
      _root_.RingHom.mem_ker, map_sub, residuePullbackRestrict_residuePullbackRestrictLift,
        sub_self]
  right_inv r := by rw [Ideal.Quotient.lift_mk, residuePullbackRestrict_residuePullbackRestrictLift]
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional formula for `PaperLib.IsLocalRing.residuePullbackConductorQuotientEquiv`. -/
theorem residuePullbackConductorQuotientEquiv_def
    (R : Subring (_root_.IsLocalRing.ResidueField W))
    (q : _root_.IsLocalRing.residuePullbackSubring R ⧸ residuePullbackConductorIdeal R) :
    residuePullbackConductorQuotientEquiv R q =
      Ideal.Quotient.lift (residuePullbackConductorIdeal R) (residuePullbackRestrict R)
        (fun _ hx ↦ _root_.RingHom.mem_ker.mp ((ker_residuePullbackRestrict R).symm ▸ hx)) q := by
  rfl

@[simp, grind =] theorem residuePullbackConductorQuotientEquiv_mk
    (R : Subring (_root_.IsLocalRing.ResidueField W))
    (x : _root_.IsLocalRing.residuePullbackSubring R) :
    residuePullbackConductorQuotientEquiv R
        (Ideal.Quotient.mk (residuePullbackConductorIdeal R) x) =
      residuePullbackRestrict R x := by rfl

@[simp, grind =] theorem residuePullbackConductorQuotientEquiv_symm_apply
    (R : Subring (_root_.IsLocalRing.ResidueField W)) (r : R) :
    (residuePullbackConductorQuotientEquiv R).symm r =
      Ideal.Quotient.mk (residuePullbackConductorIdeal R) (residuePullbackRestrictLift R r) := by
  rfl

/-- `x : residuePullbackSubring R` is a unit iff
`PaperLib.IsLocalRing.residuePullbackRestrict R x` is a unit in `R`. -/
theorem isUnit_residuePullbackSubring_iff {R : Subring (_root_.IsLocalRing.ResidueField W)}
    {x : _root_.IsLocalRing.residuePullbackSubring R} :
    IsUnit x ↔ IsUnit (residuePullbackRestrict R x) := by
  let e : _root_.IsLocalRing.residuePullbackSubring R ≃+*
      R.comap (_root_.IsLocalRing.residue W) :=
    RingEquiv.subringCongr (_root_.IsLocalRing.residuePullbackSubring_def R)
  have hcomp :
      PaperLib.RingHom.pullbackRestrict (_root_.IsLocalRing.residue W) R (e x) =
        residuePullbackRestrict R x := by
    ext
    simp only [PaperLib.RingHom.coe_pullbackRestrict_apply, coe_residuePullbackRestrict_apply,
      RingEquiv.coe_subringCongr_apply, e]
  rw [← isUnit_map_iff (e : _root_.IsLocalRing.residuePullbackSubring R →+*
        R.comap (_root_.IsLocalRing.residue W)) x,
    RingEquiv.coe_toRingHom,
    (PaperLib.RingHom.isUnit_subring_comap_iff (ρ := _root_.IsLocalRing.residue W)
      _root_.IsLocalRing.ker_residue),
    hcomp]

/-- When `R : Subring (ResidueField W)` is local, `residuePullbackSubring R` is a local ring. -/
instance instIsLocalRingResiduePullbackSubring (R : Subring (_root_.IsLocalRing.ResidueField W))
    [_root_.IsLocalRing R] :
    _root_.IsLocalRing (_root_.IsLocalRing.residuePullbackSubring R) := by
  let _ : _root_.IsLocalRing (R.comap (_root_.IsLocalRing.residue W)) :=
    PaperLib.RingHom.isLocalRing_subring_comap (ρ := _root_.IsLocalRing.residue W)
      _root_.IsLocalRing.ker_residue R
  exact (RingEquiv.subringCongr (_root_.IsLocalRing.residuePullbackSubring_def R)).symm.isLocalRing

/-- When `R` is local, `maximalIdeal (residuePullbackSubring R) =
(maximalIdeal R).comap (PaperLib.IsLocalRing.residuePullbackRestrict R)`. -/
theorem maximalIdeal_residuePullbackSubring (R : Subring (_root_.IsLocalRing.ResidueField W))
    [_root_.IsLocalRing R] :
    _root_.IsLocalRing.maximalIdeal (_root_.IsLocalRing.residuePullbackSubring R) =
      (_root_.IsLocalRing.maximalIdeal R).comap (residuePullbackRestrict R) := by
  ext x
  rw [_root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_residuePullbackSubring_iff,
    ← mem_nonunits_iff, ← _root_.IsLocalRing.mem_maximalIdeal, Ideal.mem_comap]

/-- Residue field isomorphism
`ResidueField (residuePullbackSubring R) ≃+* ResidueField R`. -/
noncomputable def residuePullbackResidueFieldEquiv
    (R : Subring (_root_.IsLocalRing.ResidueField W)) [_root_.IsLocalRing R] :
    _root_.IsLocalRing.ResidueField (_root_.IsLocalRing.residuePullbackSubring R) ≃+*
      _root_.IsLocalRing.ResidueField R :=
  have _ : IsLocalHom (residuePullbackRestrict R) :=
    ⟨fun _ hx ↦ isUnit_residuePullbackSubring_iff.mpr hx⟩
  RingEquiv.ofBijective (_root_.IsLocalRing.ResidueField.map (residuePullbackRestrict R))
    ⟨_root_.RingHom.injective (_root_.IsLocalRing.ResidueField.map (residuePullbackRestrict R)),
      fun y ↦ by
        obtain ⟨r, rfl⟩ := _root_.IsLocalRing.residue_surjective y
        obtain ⟨x, rfl⟩ := residuePullbackRestrict_surjective R r
        exact ⟨_root_.IsLocalRing.residue (_root_.IsLocalRing.residuePullbackSubring R) x,
          _root_.IsLocalRing.ResidueField.map_residue (residuePullbackRestrict R) x⟩⟩

@[simp, grind =] theorem residuePullbackResidueFieldEquiv_residue
    (R : Subring (_root_.IsLocalRing.ResidueField W)) [_root_.IsLocalRing R]
    (x : _root_.IsLocalRing.residuePullbackSubring R) :
    residuePullbackResidueFieldEquiv R
        (_root_.IsLocalRing.residue (_root_.IsLocalRing.residuePullbackSubring R) x) =
      _root_.IsLocalRing.residue R (residuePullbackRestrict R x) := by rfl

@[simp, grind =] theorem residuePullbackResidueFieldEquiv_symm_residue
    (R : Subring (_root_.IsLocalRing.ResidueField W)) [_root_.IsLocalRing R] (r : R) :
    (residuePullbackResidueFieldEquiv R).symm (_root_.IsLocalRing.residue R r) =
      _root_.IsLocalRing.residue (_root_.IsLocalRing.residuePullbackSubring R)
        (residuePullbackRestrictLift R r) := by
  conv_lhs => rw [← residuePullbackRestrict_residuePullbackRestrictLift R r]
  exact (residuePullbackResidueFieldEquiv R).symm_apply_apply
    (_root_.IsLocalRing.residue (_root_.IsLocalRing.residuePullbackSubring R)
      (residuePullbackRestrictLift R r))

end ResiduePullbackLocal

end PaperLib.IsLocalRing

section ResiduePullbackDVRUniformizer

variable {W : Type*} [CommRing W] [IsDomain W] [_root_.IsDiscreteValuationRing W]

namespace PaperLib.Irreducible

/-- Canonical uniformizer inside `IsLocalRing.residuePullbackSubring R` induced by `π : W`. -/
@[expose]
noncomputable def residuePullbackUniformizer {π : W} (hπ : Irreducible π)
    (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    _root_.IsLocalRing.residuePullbackSubring R :=
  ⟨π, _root_.IsLocalRing.mem_residuePullbackSubring_of_mem_maximalIdeal
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)⟩

/-- Definitional unfolding of `PaperLib.Irreducible.residuePullbackUniformizer`. -/
theorem residuePullbackUniformizer_def {π : W} (hπ : Irreducible π)
    (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    residuePullbackUniformizer hπ R =
      ⟨π, _root_.IsLocalRing.mem_residuePullbackSubring_of_mem_maximalIdeal
        (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)⟩ := rfl

@[simp, grind =] theorem coe_residuePullbackUniformizer {π : W}
    (hπ : Irreducible π) (R : Subring (_root_.IsLocalRing.ResidueField W)) :
    ((residuePullbackUniformizer hπ R : _root_.IsLocalRing.residuePullbackSubring R) : W) = π :=
  rfl

/-- Inside any fraction field `K` of a DVR `W`, `K` is the localization of
`IsLocalRing.residuePullbackSubring R` away from
`PaperLib.Irreducible.residuePullbackUniformizer hπ R`. -/
theorem isLocalizationAway_residuePullbackSubring {π : W} (hπ : Irreducible π)
    (R : Subring (_root_.IsLocalRing.ResidueField W)) (K : Type*) [Field K] [Algebra W K]
    [IsFractionRing W K] :
    IsLocalization.Away (residuePullbackUniformizer hπ R) K := by
  have _ : IsLocalization.Away π K := hπ.isLocalizationAway_fractionRing
  have halg_eq (t : _root_.IsLocalRing.residuePullbackSubring R) :
      algebraMap (_root_.IsLocalRing.residuePullbackSubring R) K t = algebraMap W K t.1 := rfl
  refine IsLocalization.Away.mk (residuePullbackUniformizer hπ R) ?_ (fun s ↦ ?_)
    (fun a b hab ↦ ?_)
  · rw [halg_eq, coe_residuePullbackUniformizer]; exact IsLocalization.Away.algebraMap_isUnit π
  · obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj π s
    refine ⟨n + 1, ⟨π * w, _root_.IsLocalRing.mem_residuePullbackSubring_of_mem_maximalIdeal
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)⟩, ?_⟩
    rw [halg_eq, halg_eq, coe_residuePullbackUniformizer, pow_succ, ← mul_assoc, hw, ← map_mul,
      mul_comm]
  · exact ⟨0, Subtype.ext <| by
      rw [pow_zero, one_mul, one_mul]; exact IsFractionRing.injective W K hab⟩

end PaperLib.Irreducible

namespace PaperLib.IsDiscreteValuationRing

/-- Prime ideal dichotomy in `residuePullbackSubring R` (uniformizer-avoiding branch). -/
theorem eq_bot_of_isPrime_of_residuePullbackUniformizer_notMem
    {π : W} (hπ : Irreducible π) {R : Subring (_root_.IsLocalRing.ResidueField W)}
    {P : Ideal (_root_.IsLocalRing.residuePullbackSubring R)} [P.IsPrime]
    (hπP : PaperLib.Irreducible.residuePullbackUniformizer hπ R ∉ P) : P = ⊥ := by
  by_contra hP0
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨n, u, hu⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (fun h ↦ ha0 (Subtype.ext h)) hπ
  let c : _root_.IsLocalRing.residuePullbackSubring R :=
    ⟨π * ↑(u⁻¹), _root_.IsLocalRing.mem_residuePullbackSubring_of_mem_maximalIdeal
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨↑(u⁻¹), rfl⟩)⟩
  have hpow : (PaperLib.Irreducible.residuePullbackUniformizer hπ R) ^ (n + 1) = c * a :=
    Subtype.ext <| by
      change π ^ (n + 1) = π * ↑(u⁻¹) * (a : W)
      rw [hu, pow_succ']
      calc π * π ^ n = (↑(u⁻¹) * (u : W)) * π * π ^ n := by rw [Units.inv_mul, one_mul]
        _ = π * ↑(u⁻¹) * (↑u * π ^ n) := by ring
  exact hπP (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› (n + 1) (hpow ▸ P.mul_mem_left c haP))

/-- Prime ideal dichotomy in `residuePullbackSubring R` (uniformizer-containing branch). -/
theorem residuePullbackConductorIdeal_le_of_isPrime_of_mem
    {π : W} (hπ : Irreducible π) {R : Subring (_root_.IsLocalRing.ResidueField W)}
    {P : Ideal (_root_.IsLocalRing.residuePullbackSubring R)} [P.IsPrime]
    (hπP : PaperLib.Irreducible.residuePullbackUniformizer hπ R ∈ P) :
    PaperLib.IsLocalRing.residuePullbackConductorIdeal R ≤ P := fun z hz ↦ by
  obtain ⟨w, hw⟩ :=
    Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hz : (z : W) ∈ Ideal.span {π})
  let d : _root_.IsLocalRing.residuePullbackSubring R :=
    ⟨π * w ^ 2, _root_.IsLocalRing.mem_residuePullbackSubring_of_mem_maximalIdeal
      (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton.mpr ⟨w ^ 2, rfl⟩)⟩
  have hsq : z ^ 2 = PaperLib.Irreducible.residuePullbackUniformizer hπ R * d := Subtype.ext <| by
    change (z : W) ^ 2 = π * (π * w ^ 2); rw [hw]; ring
  exact Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› 2 (hsq ▸ P.mul_mem_right d hπP)

end PaperLib.IsDiscreteValuationRing

end ResiduePullbackDVRUniformizer

namespace PaperLib.IsLocalRing

section ResiduePullbackDVR

variable {W : Type*} [CommRing W] [IsDomain W] [_root_.IsDiscreteValuationRing W]

/-- Three-prime classification for `IsLocalRing.residuePullbackSubring R` over a one-dimensional
local subring `R` of `ResidueField W`. -/
theorem eq_bot_or_eq_residuePullbackConductorIdeal_or_eq_maximalIdeal
    {R : Subring (_root_.IsLocalRing.ResidueField W)} [_root_.IsLocalRing R]
    (hspec : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal R)
    (P : Ideal (_root_.IsLocalRing.residuePullbackSubring R)) [P.IsPrime] :
    P = ⊥ ∨ P = residuePullbackConductorIdeal R ∨
      P = _root_.IsLocalRing.maximalIdeal (_root_.IsLocalRing.residuePullbackSubring R) := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible W
  by_cases hπP : PaperLib.Irreducible.residuePullbackUniformizer hπ R ∈ P
  · have hle : _root_.RingHom.ker (residuePullbackRestrict R) ≤ P := by
      rw [ker_residuePullbackRestrict R]
      exact PaperLib.IsDiscreteValuationRing.residuePullbackConductorIdeal_le_of_isPrime_of_mem
        hπ hπP
    have hsurj := residuePullbackRestrict_surjective R
    have hQprime : (P.map (residuePullbackRestrict R)).IsPrime :=
      Ideal.map_isPrime_of_surjective hsurj hle
    have hcomap : (P.map (residuePullbackRestrict R)).comap (residuePullbackRestrict R) = P := by
      rw [Ideal.comap_map_of_surjective _ hsurj, ← _root_.RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr hle]
    rcases hspec (P.map (residuePullbackRestrict R)) hQprime with hbot | hmax
    · exact Or.inr (Or.inl <| by
        rw [← hcomap, hbot, ← _root_.RingHom.ker_eq_comap_bot, ker_residuePullbackRestrict R])
    · exact Or.inr (Or.inr <| by rw [← hcomap, hmax, maximalIdeal_residuePullbackSubring R])
  · exact Or.inl
      (PaperLib.IsDiscreteValuationRing.eq_bot_of_isPrime_of_residuePullbackUniformizer_notMem
        hπ hπP)

/-- Explicit prime spectrum
`{⊥, PaperLib.IsLocalRing.residuePullbackConductorIdeal R, closedPoint _}` of
`IsLocalRing.residuePullbackSubring R` over a one-dimensional local domain `R`. -/
theorem primeSpectrum_residuePullbackSubring_univ
    {R : Subring (_root_.IsLocalRing.ResidueField W)} [_root_.IsLocalRing R]
    (hspec : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal R) :
    (Set.univ : Set (PrimeSpectrum (_root_.IsLocalRing.residuePullbackSubring R))) =
      {⊥, ⟨residuePullbackConductorIdeal R, inferInstance⟩,
        _root_.IsLocalRing.closedPoint (_root_.IsLocalRing.residuePullbackSubring R)} := by
  ext p
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, PrimeSpectrum.ext_iff,
    true_iff]
  exact eq_bot_or_eq_residuePullbackConductorIdeal_or_eq_maximalIdeal hspec p.asIdeal

/-- When `W` is a DVR and `R : Subring (ResidueField W)` is a one-dimensional local domain,
`ringKrullDim (residuePullbackSubring R) = 2`. -/
theorem ringKrullDim_residuePullbackSubring_eq_two
    {R : Subring (_root_.IsLocalRing.ResidueField W)} [_root_.IsLocalRing R]
    (hM : _root_.IsLocalRing.maximalIdeal R ≠ ⊥)
    (hspec : ∀ Q : Ideal R, Q.IsPrime → Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal R) :
    ringKrullDim (_root_.IsLocalRing.residuePullbackSubring R) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv
    (RingEquiv.subringCongr (_root_.IsLocalRing.residuePullbackSubring_def R))]
  exact PaperLib.IsDiscreteValuationRing.ringKrullDim_subring_comap_eq_two
    _root_.IsLocalRing.residue_surjective _root_.IsLocalRing.ker_residue hM hspec

/-- **Characteristic-free SFT ascent for `IsLocalRing.residuePullbackSubring`**: over a DVR `W`, if
`R : Subring (ResidueField W)` is an SFT ring, then `residuePullbackSubring R` is an SFT ring. -/
instance instIsSFTResiduePullbackSubring (R : Subring (_root_.IsLocalRing.ResidueField W))
    [PaperLib.Ring.IsSFT R] :
    PaperLib.Ring.IsSFT (_root_.IsLocalRing.residuePullbackSubring R) :=
  have _ : PaperLib.Ring.IsSFT (R.comap (_root_.IsLocalRing.residue W)) :=
    PaperLib.IsDiscreteValuationRing.isSFT_subring_comap
      _root_.IsLocalRing.residue_surjective _root_.IsLocalRing.ker_residue R
  (PaperLib.RingEquiv.isSFT_iff
    (RingEquiv.subringCongr (_root_.IsLocalRing.residuePullbackSubring_def R))).mpr inferInstance

end ResiduePullbackDVR

end PaperLib.IsLocalRing

/-! ### 4. One- and Two-Dimensional Local Non-Noetherian SFT Domains -/

namespace PaperLib.ValuationRing

section SeidenbergExamples

variable (k : Type*) [Field k]

/-- **Seidenberg's one-dimensional local non-Noetherian domain is SFT**: over any field `k`,
`ValuationRing.seidenbergSubring k` (`k + X k(Y)⟦X⟧`) is an SFT ring, obtained by applying DVR
pullback SFT ascent to `W = PowerSeries (RatFunc k)` along `PowerSeries.constantCoeff` and the
field-isomorphic subring `(algebraMap k (RatFunc k)).range`. -/
instance instIsSFTSeidenbergSubring :
    PaperLib.Ring.IsSFT (_root_.ValuationRing.seidenbergSubring k) := by
  have _ : PaperLib.Ring.IsSFT (algebraMap k (RatFunc k)).range :=
    (inferInstance : PaperLib.Ring.IsSFT k).of_surjective
      (algebraMap k (RatFunc k)).rangeRestrict_surjective
  have _ : PaperLib.Ring.IsSFT ((algebraMap k (RatFunc k)).range.comap
      (PowerSeries.constantCoeff (R := RatFunc k))) :=
    PaperLib.IsDiscreteValuationRing.isSFT_subring_comap
      (PowerSeries.constantCoeff_surj (R := RatFunc k))
      PowerSeries.ker_coeff_eq_max_ideal
      (algebraMap k (RatFunc k)).range
  exact (PaperLib.RingEquiv.isSFT_iff
    (RingEquiv.subringCongr (_root_.ValuationRing.seidenbergSubring_def k))).mpr inferInstance

/-- Concrete rational specialization: Seidenberg's one-dimensional local non-Noetherian domain
`ValuationRing.seidenbergSubring ℚ` (`ℚ + X ℚ(Y)⟦X⟧`) is an SFT ring. -/
theorem isSFT_seidenbergSubring_rat :
    PaperLib.Ring.IsSFT (_root_.ValuationRing.seidenbergSubring ℚ) := inferInstance

/-- **Iterated Seidenberg pullback subring**
`T₂(k) := A_k + Z · Frac(A_k)⟦Z⟧ ⊆ PowerSeries (FractionRing (seidenbergSubring k))`, obtained by
pulling back `A_k = seidenbergSubring k` inside `FractionRing (seidenbergSubring k)` along
`PowerSeries.constantCoeff`. -/
@[expose]
noncomputable def iteratedSeidenbergSubring :
    Subring (PowerSeries (FractionRing (_root_.ValuationRing.seidenbergSubring k))) :=
  (algebraMap (_root_.ValuationRing.seidenbergSubring k)
      (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range.comap
    PowerSeries.constantCoeff

/-- Definitional unfolding of `PaperLib.ValuationRing.iteratedSeidenbergSubring`. -/
theorem iteratedSeidenbergSubring_def :
    iteratedSeidenbergSubring k =
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
          (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range.comap
        PowerSeries.constantCoeff := rfl

@[simp, grind =] theorem mem_iteratedSeidenbergSubring_iff
    {f : PowerSeries (FractionRing (_root_.ValuationRing.seidenbergSubring k))} :
    f ∈ iteratedSeidenbergSubring k ↔
      PowerSeries.constantCoeff f ∈
        (algebraMap (_root_.ValuationRing.seidenbergSubring k)
          (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range := Iff.rfl

private noncomputable def seidenbergRangeEquiv :
    _root_.ValuationRing.seidenbergSubring k ≃+*
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range :=
  RingEquiv.ofBijective
    (algebraMap (_root_.ValuationRing.seidenbergSubring k)
      (FractionRing (_root_.ValuationRing.seidenbergSubring k))).rangeRestrict
    ⟨fun _ _ h ↦ IsFractionRing.injective (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k)) (congrArg Subtype.val h),
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k))).rangeRestrict_surjective⟩

private lemma seidenbergRange_maximalIdeal_ne_bot :
    let R₁ := (algebraMap (_root_.ValuationRing.seidenbergSubring k)
      (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range
    let _ : _root_.IsLocalRing R₁ := (seidenbergRangeEquiv k).isLocalRing
    _root_.IsLocalRing.maximalIdeal R₁ ≠ ⊥ := by
  let R₁ := (algebraMap (_root_.ValuationRing.seidenbergSubring k)
    (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range
  let e : _root_.ValuationRing.seidenbergSubring k ≃+* R₁ := seidenbergRangeEquiv k
  let _ : _root_.IsLocalRing R₁ := e.isLocalRing
  refine (Submodule.ne_bot_iff _).mpr ⟨e (_root_.ValuationRing.seidenbergS k), ?_, ?_⟩
  · rw [_root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have huA : IsUnit (_root_.ValuationRing.seidenbergS k) :=
      (isUnit_map_iff (e : _root_.ValuationRing.seidenbergSubring k →+* R₁)
        (_root_.ValuationRing.seidenbergS k)).mp hu
    have hmA : _root_.ValuationRing.seidenbergS k ∈
        _root_.IsLocalRing.maximalIdeal (_root_.ValuationRing.seidenbergSubring k) := by
      rw [_root_.ValuationRing.maximalIdeal_seidenbergSubring k,
        _root_.ValuationRing.mem_seidenbergMaximalIdeal_iff,
        _root_.ValuationRing.coe_seidenbergS]; simp
    exact hmA huA
  · intro h0
    have hS0 : _root_.ValuationRing.seidenbergS k = 0 := e.injective (h0.trans (map_zero e).symm)
    have h1 := congrArg
      (fun x : _root_.ValuationRing.seidenbergSubring k ↦ PowerSeries.coeff 1 x.1) hS0
    simp at h1

private lemma seidenbergRange_eq_bot_or_eq_maximalIdeal
    (Q : Ideal (algebraMap (_root_.ValuationRing.seidenbergSubring k)
      (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range)
    (hQ : Q.IsPrime) :
    let _ : _root_.IsLocalRing
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range :=
      (seidenbergRangeEquiv k).isLocalRing
    Q = ⊥ ∨ Q = _root_.IsLocalRing.maximalIdeal _ := by
  let R₁ := (algebraMap (_root_.ValuationRing.seidenbergSubring k)
    (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range
  let e : _root_.ValuationRing.seidenbergSubring k ≃+* R₁ := seidenbergRangeEquiv k
  let _ : _root_.IsLocalRing R₁ := e.isLocalRing
  have _ : (Q.comap (e : _root_.ValuationRing.seidenbergSubring k →+* R₁)).IsPrime := hQ.comap _
  rcases _root_.ValuationRing.eq_bot_or_eq_seidenbergMaximalIdeal_of_isPrime
      (Q.comap (e : _root_.ValuationRing.seidenbergSubring k →+* R₁)) with hc_bot | hc_max
  · left
    have hmap := congrArg (Ideal.map (e : _root_.ValuationRing.seidenbergSubring k →+* R₁)) hc_bot
    rwa [Ideal.map_comap_of_surjective (e : _root_.ValuationRing.seidenbergSubring k →+* R₁)
        e.surjective, Ideal.map_bot] at hmap
  · right
    rw [← _root_.ValuationRing.maximalIdeal_seidenbergSubring k] at hc_max
    have hmax_comap : (_root_.IsLocalRing.maximalIdeal R₁).comap
          (e : _root_.ValuationRing.seidenbergSubring k →+* R₁) =
        _root_.IsLocalRing.maximalIdeal (_root_.ValuationRing.seidenbergSubring k) := by
      ext x
      rw [Ideal.mem_comap, _root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        _root_.IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact not_iff_not.mpr
        (isUnit_map_iff (e : _root_.ValuationRing.seidenbergSubring k →+* R₁) x)
    exact Ideal.comap_injective_of_surjective _ e.surjective (hc_max.trans hmax_comap.symm)

/-- `PaperLib.ValuationRing.iteratedSeidenbergSubring k` is an integral domain. -/
instance instIsDomainIteratedSeidenberg : IsDomain (iteratedSeidenbergSubring k) :=
  Subring.instIsDomainSubtypeMem (iteratedSeidenbergSubring k)

/-- `PaperLib.ValuationRing.iteratedSeidenbergSubring k` is a local ring. -/
instance instIsLocalRingIteratedSeidenberg : _root_.IsLocalRing (iteratedSeidenbergSubring k) := by
  let _ : _root_.IsLocalRing
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range :=
    (seidenbergRangeEquiv k).isLocalRing
  exact PaperLib.RingHom.isLocalRing_subring_comap
    (ρ := PowerSeries.constantCoeff
      (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
    PowerSeries.ker_coeff_eq_max_ideal
    (algebraMap (_root_.ValuationRing.seidenbergSubring k)
      (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range

/-- `PaperLib.ValuationRing.iteratedSeidenbergSubring k` is an SFT ring. -/
instance instIsSFTIteratedSeidenberg : PaperLib.Ring.IsSFT (iteratedSeidenbergSubring k) := by
  let _ : PaperLib.Ring.IsSFT
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range :=
    (PaperLib.RingEquiv.isSFT_iff (seidenbergRangeEquiv k)).mp inferInstance
  exact PaperLib.IsDiscreteValuationRing.isSFT_subring_comap
    (PowerSeries.constantCoeff_surj
      (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
    PowerSeries.ker_coeff_eq_max_ideal
    (algebraMap (_root_.ValuationRing.seidenbergSubring k)
      (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range

/-- Explicit three-element prime spectrum of `PaperLib.ValuationRing.iteratedSeidenbergSubring k`:
`Spec(T₂(k)) = {⊥, Z · Frac(A_k)⟦Z⟧, maximalIdeal T₂(k)}`. -/
theorem primeSpectrum_iteratedSeidenberg_univ :
    (Set.univ : Set (PrimeSpectrum (iteratedSeidenbergSubring k))) =
      {⊥, ⟨PaperLib.RingHom.pullbackConductorIdeal
            (PowerSeries.constantCoeff
              (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
            (algebraMap (_root_.ValuationRing.seidenbergSubring k)
              (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range,
          PaperLib.RingHom.isPrime_pullbackConductorIdeal
            (ρ := PowerSeries.constantCoeff
              (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
            PowerSeries.ker_coeff_eq_max_ideal _⟩,
        _root_.IsLocalRing.closedPoint (iteratedSeidenbergSubring k)} := by
  let R₁ := (algebraMap (_root_.ValuationRing.seidenbergSubring k)
    (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range
  let _ : _root_.IsLocalRing R₁ := (seidenbergRangeEquiv k).isLocalRing
  ext p
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, PrimeSpectrum.ext_iff,
    true_iff]
  have hmax : _root_.IsLocalRing.maximalIdeal (iteratedSeidenbergSubring k) =
      PaperLib.RingHom.pullbackMaximalIdeal
        (PowerSeries.constantCoeff
          (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
        R₁ :=
    PaperLib.RingHom.maximalIdeal_subring_comap
      (ρ := PowerSeries.constantCoeff
        (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
      PowerSeries.ker_coeff_eq_max_ideal R₁
  change p.asIdeal = ⊥ ∨ p.asIdeal = _ ∨ p.asIdeal = _root_.IsLocalRing.maximalIdeal _
  rw [hmax]
  open PaperLib.IsDiscreteValuationRing in
  exact @eq_bot_or_eq_pullbackConductorIdeal_or_eq_pullbackMaximalIdeal
    _ _ _ _ _ _ _
    (PowerSeries.constantCoeff_surj
      (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
    PowerSeries.ker_coeff_eq_max_ideal R₁ _ (seidenbergRange_eq_bot_or_eq_maximalIdeal k)
    p.asIdeal p.isPrime

/-- `PaperLib.ValuationRing.iteratedSeidenbergSubring k` has Krull dimension `2`. -/
@[simp] theorem ringKrullDim_iteratedSeidenberg : ringKrullDim (iteratedSeidenbergSubring k) = 2 :=
  let _ : _root_.IsLocalRing
      (algebraMap (_root_.ValuationRing.seidenbergSubring k)
        (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range :=
    (seidenbergRangeEquiv k).isLocalRing
  PaperLib.IsDiscreteValuationRing.ringKrullDim_subring_comap_eq_two
    (PowerSeries.constantCoeff_surj
      (R := FractionRing (_root_.ValuationRing.seidenbergSubring k)))
    PowerSeries.ker_coeff_eq_max_ideal (seidenbergRange_maximalIdeal_ne_bot k)
    (seidenbergRange_eq_bot_or_eq_maximalIdeal k)

/-- `PaperLib.ValuationRing.iteratedSeidenbergSubring k` is not Noetherian, since it surjects onto
the non-Noetherian ring `ValuationRing.seidenbergSubring k`. -/
theorem not_isNoetherianRing_iteratedSeidenberg :
    ¬ IsNoetherianRing (iteratedSeidenbergSubring k) := fun _ ↦ by
  let ρ₂ :=
    PowerSeries.constantCoeff (R := FractionRing (_root_.ValuationRing.seidenbergSubring k))
  let R₁ := (algebraMap (_root_.ValuationRing.seidenbergSubring k)
    (FractionRing (_root_.ValuationRing.seidenbergSubring k))).range
  have hnoeth_R₁ : IsNoetherianRing R₁ :=
    isNoetherianRing_of_surjective (iteratedSeidenbergSubring k) R₁
      (PaperLib.RingHom.pullbackRestrict ρ₂ R₁)
      (PaperLib.RingHom.pullbackRestrict_surjective PowerSeries.constantCoeff_surj R₁)
  exact _root_.ValuationRing.not_isNoetherianRing_seidenbergSubring k
    (isNoetherianRing_of_surjective R₁ (_root_.ValuationRing.seidenbergSubring k)
      (seidenbergRangeEquiv k).symm.toRingHom (seidenbergRangeEquiv k).symm.surjective)

/-- **Two-dimensional local non-Noetherian SFT domain over `ℚ`**:
`PaperLib.ValuationRing.iteratedSeidenbergSubring ℚ` is a two-dimensional local integral domain that
is an SFT ring (`PaperLib.Ring.IsSFT`) but not Noetherian (`¬ IsNoetherianRing`). -/
theorem iteratedSeidenberg_rat_summary :
    IsDomain (iteratedSeidenbergSubring ℚ) ∧
      _root_.IsLocalRing (iteratedSeidenbergSubring ℚ) ∧
      PaperLib.Ring.IsSFT (iteratedSeidenbergSubring ℚ) ∧
      ringKrullDim (iteratedSeidenbergSubring ℚ) = 2 ∧
      ¬ IsNoetherianRing (iteratedSeidenbergSubring ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, ringKrullDim_iteratedSeidenberg ℚ,
    not_isNoetherianRing_iteratedSeidenberg ℚ⟩

end SeidenbergExamples

end PaperLib.ValuationRing
