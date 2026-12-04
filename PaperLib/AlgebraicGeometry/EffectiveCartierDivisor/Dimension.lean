module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.CohenMacaulay.RegularSequence

/-!
# Krull Dimension Drop, Pure Codimension One, and Cohen–Macaulay Permanence

We establish the local and global Krull dimension and Cohen–Macaulay properties of closed
subschemes cut out by effective Cartier divisors (`Scheme.IdealSheafData.IsEffectiveCartier`).

1. **Stalk quotient by a regular nonunit**: On an arbitrary scheme `X`, at every point `y` of the
   closed subscheme `D = I.subscheme` of an effective Cartier divisor `I`, the stalk
   $\mathcal{O}_{D,y}$ is isomorphic to the quotient of the ambient local ring
   $\mathcal{O}_{X, \iota(y)}$ by a regular element of its maximal ideal.
2. **Exact stalk Krull dimension drop and pure codimension one**: On a locally Noetherian scheme
   `X`, every point `y` of `D = I.subscheme` satisfies
   $\dim \mathcal{O}_{D,y} + 1 = \dim \mathcal{O}_{X, \iota(y)}$, giving pure codimension one at
   dimension-zero stalks of `D` and the global inequality $\dim D + 1 \le \dim X$ whenever `D` is
   nonempty (`I ≠ ⊤`).
3. **Cohen–Macaulay permanence (descent and ambient ascent)**: On a locally Noetherian scheme `X`,
   the stalk $\mathcal{O}_{D,y}$ is Cohen–Macaulay if and only if $\mathcal{O}_{X, \iota(y)}$ is
   Cohen–Macaulay. Consequently `D` is a Cohen–Macaulay scheme whenever `X` is Cohen–Macaulay, and
   conversely Cohen–Macaulayness of `D` ascends to every ambient stalk along `I.support`.
4. **Singular Cohen–Macaulay witness**: On
   $\mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X][Y]$, the cuspidal cubic
   $Y^2 - X^3 = 0$ cuts out a nonempty effective Cartier divisor of Krull dimension $1$ that is
   Cohen–Macaulay yet not regular, since its coordinate domain
   $\mathbb{Q}[X, Y]/(Y^2 - X^3) \cong \mathbb{Q}[T^2, T^3]$ is not integrally closed.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.nonempty_subscheme_iff_ne_top`: nonemptiness of
  `I.subscheme` characterized by `I ≠ ⊤`.
* `IsEffectiveCartier.exists_stalk_subscheme_ringEquiv_quotient`: presentation of each divisor
  stalk $\mathcal{O}_{D,y}$ on an arbitrary scheme as $\mathcal{O}_{X, \iota(y)} / (r)$ for a
  regular element `r` in the maximal ideal.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.ringKrullDim_stalk_subscheme_add_one`
  and `IsEffectiveCartier.topologicalKrullDim_subscheme_add_one_le`:
  exact stalk Krull dimension drop and global dimension inequality on locally Noetherian schemes.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isCohenMacaulay_stalk_subscheme_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isCohenMacaulay_subscheme`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isCohenMacaulay_stalk_of_mem_support`:
  stalkwise equivalence, global descent, and ambient ascent of the Cohen–Macaulay property.
* `AlgebraicGeometry.Scheme.IdealSheafData.cuspidalCubicIdealSheaf`: the cuspidal cubic on
  $\mathbb{A}^2_{\mathbb{Q}}$, a singular one-dimensional Cohen–Macaulay effective Cartier divisor.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped Pointwise

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

section StalkQuotient

variable {X : Scheme.{u}}

/-- The closed subscheme `I.subscheme` cut out by an ideal sheaf `I` is nonempty if and only if
`I ≠ ⊤`. -/
theorem nonempty_subscheme_iff_ne_top {I : X.IdealSheafData} :
    Nonempty I.subscheme ↔ I ≠ ⊤ := by
  rw [← not_isEmpty_iff, not_iff_not, ← I.ker_subschemeι, Scheme.Hom.ker_eq_top_iff_isEmpty,
    I.ker_subschemeι]

/-- At every point `y` of the closed subscheme `I.subscheme` of an effective Cartier divisor `I` on
an arbitrary scheme `X`, there exists a regular element `r` in the maximal ideal of the ambient
local ring $\mathcal{O}_{X, \iota(y)}$ such that
$\mathcal{O}_{I.subscheme, y} \cong \mathcal{O}_{X, \iota(y)} / (r)$. -/
theorem IsEffectiveCartier.exists_stalk_subscheme_ringEquiv_quotient {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (y : I.subscheme) :
    ∃ r : X.presheaf.stalk (I.subschemeι y),
      IsSMulRegular (X.presheaf.stalk (I.subschemeι y)) r ∧
      r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (I.subschemeι y)) ∧
      Nonempty (I.subscheme.presheaf.stalk y ≃+*
        X.presheaf.stalk (I.subschemeι y) ⧸ Ideal.span {r}) := by
  set x := I.subschemeι y
  have hx : x ∈ I.support := by
    rw [← SetLike.mem_coe, ← I.range_subschemeι]
    exact ⟨y, rfl⟩
  obtain ⟨U, hxU, a, ha, hUa⟩ := (isEffectiveCartier_iff I).mp hI x
  let A : Type u := X.presheaf.stalk x
  let B : Type u := I.subscheme.presheaf.stalk y
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  let P := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : Module.Flat Γ(X, U) A := IsLocalization.flat A P.primeCompl
  let r : A := algebraMap Γ(X, U) A a
  have hr_reg : IsSMulRegular A r := ha.of_flat
  have hr_max : r ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hz := (mem_support_iff_of_mem hxU).mp hx
    exact (X.mem_zeroLocus_iff _ x).mp hz a
      (hUa ▸ Ideal.mem_span_singleton_self a) ((X.mem_basicOpen a x hxU).mpr hu)
  let φ : A →+* B := (I.subschemeι.stalkMap y).hom
  have hsurj : Function.Surjective φ := I.subschemeι.stalkMap_surjective y
  have hker : RingHom.ker φ = Ideal.span {r} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · intro z hz
      obtain ⟨⟨s, t⟩, hzt⟩ := IsLocalization.surj P.primeCompl z
      have ht_unit : IsUnit (algebraMap Γ(X, U) A t.1) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff A P t.1).mpr t.2
      have hyV : y ∈ I.subschemeι ⁻¹ᵁ U.1 := hxU
      have hφs : I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ U.1) y hyV
          (I.subschemeι.app U.1 s) = 0 := by
        have h0 : φ (X.presheaf.germ U.1 x hxU s) = 0 := by
          change φ (algebraMap Γ(X, U) A s) = 0
          rw [← hzt, map_mul, RingHom.mem_ker.mp hz, zero_mul]
        exact (I.subschemeι.germ_stalkMap_apply U.1 y hyV s).symm.trans h0
      have hV : IsAffineOpen (I.subschemeι ⁻¹ᵁ U.1) := U.2.preimage I.subschemeι
      let := TopCat.Presheaf.algebra_section_stalk I.subscheme.presheaf ⟨y, hyV⟩
      have := hV.isLocalization_stalk ⟨y, hyV⟩
      let Q := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
      obtain ⟨u', hu's⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl B
        (I.subschemeι.app U.1 s)).mp hφs
      obtain ⟨u, hu⟩ := I.subschemeι_app_surjective U u'.1
      have hu'_unit : IsUnit (algebraMap Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) B u'.1) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff B Q u'.1).mpr u'.2
      have hu_map : φ (algebraMap Γ(X, U) A u) =
          algebraMap Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) B u'.1 := by
        change I.subschemeι.stalkMap y (X.presheaf.germ U.1 x hxU u) = _
        rw [I.subschemeι.germ_stalkMap_apply, hu]
        rfl
      have hu_unit : IsUnit (algebraMap Γ(X, U) A u) :=
        isUnit_of_map_unit φ _ (hu_map.symm ▸ hu'_unit)
      have hus : u * s ∈ Ideal.span {a} := by
        rw [← hUa, ← I.ker_subschemeι_app U, RingHom.mem_ker, map_mul]
        change I.subschemeι.app U.1 u * I.subschemeι.app U.1 s = 0
        rw [hu, hu's]
      obtain ⟨c, hca⟩ := Ideal.mem_span_singleton.mp hus
      have hprod : (algebraMap Γ(X, U) A u * algebraMap Γ(X, U) A t.1) * z ∈ Ideal.span {r} := by
        have heq : (algebraMap Γ(X, U) A u * algebraMap Γ(X, U) A t.1) * z =
            algebraMap Γ(X, U) A c * r := by
          calc
            (algebraMap Γ(X, U) A u * algebraMap Γ(X, U) A t.1) * z
                = algebraMap Γ(X, U) A u * (z * algebraMap Γ(X, U) A t.1) := by ring
            _ = algebraMap Γ(X, U) A u * algebraMap Γ(X, U) A s := by rw [hzt]
            _ = algebraMap Γ(X, U) A (u * s) := (map_mul _ _ _).symm
            _ = algebraMap Γ(X, U) A (a * c) := by rw [hca]
            _ = algebraMap Γ(X, U) A c * r := by rw [map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self r)
      exact (Ideal.unit_mul_mem_iff_mem _ (hu_unit.mul ht_unit)).mp hprod
    · rw [RingHom.mem_ker]
      change I.subschemeι.stalkMap y (X.presheaf.germ U.1 x hxU a) = 0
      rw [I.subschemeι.germ_stalkMap_apply]
      have ha0 : I.subschemeι.app U.1 a = 0 := by
        rw [← RingHom.mem_ker, I.ker_subschemeι_app U, hUa]
        exact Ideal.mem_span_singleton_self a
      rw [ha0, map_zero]
  exact ⟨r, hr_reg, hr_max, ⟨(RingHom.quotientKerEquivOfSurjective hsurj).symm.trans
    (Ideal.quotEquivOfEq hker)⟩⟩

end StalkQuotient

section LocallyNoetherianDimensionAndCM

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **Exact stalk Krull dimension drop along an effective Cartier divisor.** On a locally
Noetherian scheme `X`, every point `y` of the closed subscheme `I.subscheme` cut out by an
effective Cartier divisor satisfies
`ringKrullDim (I.subscheme.presheaf.stalk y) + 1 =`
`ringKrullDim (X.presheaf.stalk (I.subschemeι y))`. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_subscheme_add_one {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (y : I.subscheme) :
    ringKrullDim (I.subscheme.presheaf.stalk y) + 1 =
      ringKrullDim (X.presheaf.stalk (I.subschemeι y)) := by
  obtain ⟨r, hr_reg, hr_max, ⟨e⟩⟩ := hI.exists_stalk_subscheme_ringEquiv_quotient y
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hr_reg hr_max

/-- At a point `y` of an effective Cartier divisor on a locally Noetherian scheme `X`, the ambient
local ring $\mathcal{O}_{X, \iota(y)}$ has Krull dimension `1` if and only if the divisor stalk
$\mathcal{O}_{I.subscheme, y}$ has Krull dimension `0`. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_eq_one_iff {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (y : I.subscheme) :
    ringKrullDim (X.presheaf.stalk (I.subschemeι y)) = 1 ↔
      ringKrullDim (I.subscheme.presheaf.stalk y) = 0 := by
  rw [← hI.ringKrullDim_stalk_subscheme_add_one y]
  change ringKrullDim (I.subscheme.presheaf.stalk y) + 1 = (0 : WithBot ℕ∞) + 1 ↔ _
  exact ENat.WithBot.add_one_cancel

/-- If the stalk of `I.subscheme` at `y` has Krull dimension `0` (for example at the generic point
of any irreducible component of `I.subscheme`), then the ambient stalk at `I.subschemeι y` has
Krull dimension `1`. -/
theorem IsEffectiveCartier.ringKrullDim_stalk_eq_one_of_ringKrullDim_stalk_subscheme_eq_zero
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {y : I.subscheme}
    (hy : ringKrullDim (I.subscheme.presheaf.stalk y) = 0) :
    ringKrullDim (X.presheaf.stalk (I.subschemeι y)) = 1 :=
  (hI.ringKrullDim_stalk_eq_one_iff y).mpr hy

/-- At a point `y` of an effective Cartier divisor on a locally Noetherian scheme `X`, the ambient
point `I.subschemeι y` has codimension (`Order.coheight`) `1` in `X` if and only if the divisor
stalk at `y` has Krull dimension `0`. -/
theorem IsEffectiveCartier.coheight_subschemeι_eq_one_iff {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (y : I.subscheme) :
    Order.coheight (I.subschemeι y) = 1 ↔
      ringKrullDim (I.subscheme.presheaf.stalk y) = 0 := by
  rw [← hI.ringKrullDim_stalk_eq_one_iff y, ringKrullDim_stalk_eq_coheight]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- **Pure codimension one of effective Cartier divisors.** Every dimension-zero stalk `y` of an
effective Cartier divisor `I.subscheme` on a locally Noetherian scheme `X` maps to a codimension-one
point of `X`. -/
theorem IsEffectiveCartier.coheight_subschemeι_eq_one_of_ringKrullDim_stalk_subscheme_eq_zero
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) {y : I.subscheme}
    (hy : ringKrullDim (I.subscheme.presheaf.stalk y) = 0) :
    Order.coheight (I.subschemeι y) = 1 :=
  (hI.coheight_subschemeι_eq_one_iff y).mpr hy

/-- **Global Krull dimension inequality for nonempty effective Cartier divisors.** On a locally
Noetherian scheme `X`, every nonempty effective Cartier divisor `I.subscheme` satisfies
`topologicalKrullDim I.subscheme + 1 ≤ topologicalKrullDim X`. -/
theorem IsEffectiveCartier.topologicalKrullDim_subscheme_add_one_le {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [Nonempty I.subscheme] :
    topologicalKrullDim I.subscheme + 1 ≤ topologicalKrullDim X := by
  have hpoint (y : I.subscheme) :
      (Order.coheight y : WithBot ℕ∞) + 1 ≤ topologicalKrullDim X := by
    rw [← ringKrullDim_stalk_eq_coheight, hI.ringKrullDim_stalk_subscheme_add_one y,
      ringKrullDim_stalk_eq_coheight]
    exact TauCeti.coheight_le_topologicalKrullDim (I.subschemeι y)
  cases hM : topologicalKrullDim X using WithBot.recBotCoe with
  | bot =>
    obtain ⟨y₀⟩ := ‹Nonempty I.subscheme›
    have h0 := hpoint y₀
    rw [hM, le_bot_iff, WithBot.add_eq_bot] at h0
    exact (h0.elim (WithBot.coe_ne_bot) (by decide)).elim
  | coe m =>
    cases m using ENat.recTopCoe with
    | top =>
      change topologicalKrullDim I.subscheme + 1 ≤ ⊤
      exact le_top
    | coe n =>
      rcases n with _ | k
      · obtain ⟨y₀⟩ := ‹Nonempty I.subscheme›
        have h0 := hpoint y₀
        rw [hM, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at h0
        exact absurd h0 (by simp)
      · have hle : topologicalKrullDim I.subscheme ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
          rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
          refine iSup_le fun y ↦ ?_
          have hy := hpoint y
          rw [hM, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe,
            Nat.cast_add, Nat.cast_one] at hy
          exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hy)
        calc
          topologicalKrullDim I.subscheme + 1
              ≤ ((k : ℕ∞) : WithBot ℕ∞) + 1 := add_le_add_left hle 1
          _ = (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
            rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one]

/-- Variant of `topologicalKrullDim_subscheme_add_one_le` phrased in terms of `I ≠ ⊤`. -/
theorem IsEffectiveCartier.topologicalKrullDim_subscheme_add_one_le_of_ne_top
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hItop : I ≠ ⊤) :
    topologicalKrullDim I.subscheme + 1 ≤ topologicalKrullDim X := by
  have : Nonempty I.subscheme := nonempty_subscheme_iff_ne_top.mpr hItop
  exact hI.topologicalKrullDim_subscheme_add_one_le

/-- **Stalkwise Cohen–Macaulay equivalence along an effective Cartier divisor.** On a locally
Noetherian scheme `X`, at every point `y` of an effective Cartier divisor `I.subscheme`, the
divisor stalk $\mathcal{O}_{I.subscheme, y}$ is Cohen–Macaulay if and only if the ambient stalk
$\mathcal{O}_{X, \iota(y)}$ is Cohen–Macaulay. -/
theorem IsEffectiveCartier.isCohenMacaulay_stalk_subscheme_iff {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (y : I.subscheme) :
    Module.IsCohenMacaulay (I.subscheme.presheaf.stalk y) (I.subscheme.presheaf.stalk y) ↔
      Module.IsCohenMacaulay (X.presheaf.stalk (I.subschemeι y))
        (X.presheaf.stalk (I.subschemeι y)) := by
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  obtain ⟨r, hr_reg, hr_max, ⟨e⟩⟩ := hI.exists_stalk_subscheme_ringEquiv_quotient y
  let A : Type u := X.presheaf.stalk (I.subschemeι y)
  have : Nontrivial (A ⧸ Ideal.span {r}) := e.symm.toEquiv.nontrivial
  have : IsLocalRing (A ⧸ Ideal.span {r}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hspan : r • (⊤ : Ideal A) = Ideal.span {r} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  exact e.isCohenMacaulay_self_iff.trans <|
    (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective Ideal.Quotient.mk_surjective).symm
      |>.trans <|
    (Submodule.quotEquivOfEq _ _ hspan).symm.isCohenMacaulay_iff.trans
      (Module.isCohenMacaulay_quotSMulTop_iff hr_reg hr_max)

/-- **Ambient Cohen–Macaulay ascent along an effective Cartier divisor.** If the closed subscheme
`I.subscheme` of an effective Cartier divisor on a locally Noetherian scheme `X` is Cohen–Macaulay,
then every ambient local ring $\mathcal{O}_{X,x}$ at a point `x ∈ I.support` is Cohen–Macaulay. -/
theorem IsEffectiveCartier.isCohenMacaulay_stalk_of_mem_support {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) [I.subscheme.IsCohenMacaulay] {x : X} (hx : x ∈ I.support) :
    Module.IsCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x) := by
  have hmem : x ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι]
    exact hx
  obtain ⟨y, rfl⟩ := hmem
  exact (hI.isCohenMacaulay_stalk_subscheme_iff y).mp
    (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk y)

end LocallyNoetherianDimensionAndCM

section GlobalCohenMacaulayDescent

variable {X : Scheme.{u}} [X.IsCohenMacaulay]

/-- **Global Cohen–Macaulay descent to effective Cartier divisors.** Every effective Cartier divisor
on a Cohen–Macaulay scheme is itself a Cohen–Macaulay scheme. -/
theorem IsEffectiveCartier.isCohenMacaulay_subscheme {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : I.subscheme.IsCohenMacaulay := by
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  exact ⟨fun y ↦ (hI.isCohenMacaulay_stalk_subscheme_iff y).mpr
    (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk (I.subschemeι y))⟩

end GlobalCohenMacaulayDescent

/-! ### Singular Cohen–Macaulay Witness on $\mathbb{A}^2_{\mathbb{Q}}$ -/

section CuspidalCubicWitness

open Polynomial

/-- The cuspidal cubic polynomial $Y^2 - X^3 \in \mathbb{Q}[X][Y]$. -/
noncomputable def cuspidalCubicPoly : Polynomial (Polynomial ℚ) :=
  X ^ 2 - C (X ^ 3)

/-- Unfolding formula for `cuspidalCubicPoly`. -/
theorem cuspidalCubicPoly_def :
    cuspidalCubicPoly = (X ^ 2 - C (X ^ 3) : Polynomial (Polynomial ℚ)) :=
  (rfl)

private lemma cuspidalCubicPoly_monic : cuspidalCubicPoly.Monic :=
  monic_X_pow_sub_C (X ^ 3 : Polynomial ℚ) (by decide : 2 ≠ 0)

private lemma natDegree_cuspidalCubicPoly : cuspidalCubicPoly.natDegree = 2 :=
  natDegree_X_pow_sub_C (n := 2) (a := (X ^ 3 : Polynomial ℚ))

private lemma not_isUnit_cuspidalCubicPoly : ¬ IsUnit cuspidalCubicPoly := by
  intro hu
  have hdeg := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_cuspidalCubicPoly] at hdeg
  omega

private noncomputable def cuspidalParamHom : Polynomial (Polynomial ℚ) →+* Polynomial ℚ :=
  eval₂RingHom (expand ℚ 2).toRingHom (X ^ 3)

private lemma cuspidalParamHom_C (p : Polynomial ℚ) :
    cuspidalParamHom (C p) = expand ℚ 2 p := by
  simp only [cuspidalParamHom, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private lemma cuspidalParamHom_X : cuspidalParamHom X = X ^ 3 := by
  simp only [cuspidalParamHom, coe_eval₂RingHom, eval₂_X]

private lemma cuspidalParamHom_cuspidalCubicPoly : cuspidalParamHom cuspidalCubicPoly = 0 := by
  rw [cuspidalCubicPoly_def, map_sub, map_pow, cuspidalParamHom_X, cuspidalParamHom_C,
    map_pow, expand_X]
  ring

private lemma eq_C_add_C_mul_X_of_degree_lt_two {R : Type*} [CommRing R] {r : Polynomial R}
    (hr : r.degree < 2) : r = C (r.coeff 0) + C (r.coeff 1) * X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hlt : r.degree < ((n + 2 : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le hr (by exact_mod_cast Nat.le_add_left 2 n)
    rw [coeff_eq_zero_of_degree_lt hlt]
    simp

private lemma ker_cuspidalParamHom :
    RingHom.ker cuspidalParamHom = Ideal.span {cuspidalCubicPoly} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr cuspidalParamHom_cuspidalCubicPoly)
  intro P hP
  rw [RingHom.mem_ker] at hP
  have hdiv := (modByMonic_add_div P cuspidalCubicPoly).symm
  have hdeg : (P %ₘ cuspidalCubicPoly).degree < 2 := by
    have hlt := degree_modByMonic_lt P cuspidalCubicPoly_monic
    rwa [degree_eq_natDegree cuspidalCubicPoly_monic.ne_zero, natDegree_cuspidalCubicPoly] at hlt
  set r := P %ₘ cuspidalCubicPoly
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := eq_C_add_C_mul_X_of_degree_lt_two hdeg
  have hφr : cuspidalParamHom r = 0 := by
    have hmap := congrArg cuspidalParamHom hdiv
    rw [hP, map_add, map_mul, cuspidalParamHom_cuspidalCubicPoly, zero_mul, add_zero] at hmap
    exact hmap.symm
  rw [hr_eq, map_add, map_mul, cuspidalParamHom_C, cuspidalParamHom_C, cuspidalParamHom_X] at hφr
  have hb : r.coeff 1 = 0 := by
    ext k
    have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff (2 * k + 3)) hφr
    rw [coeff_add, coeff_zero, coeff_mul_X_pow] at hc
    have hodd : ¬ (2 ∣ 2 * k + 3) := by omega
    rw [coeff_expand (by decide : 0 < 2)] at hc
    simp only [hodd, ↓reduceIte, zero_add, coeff_expand_mul' (by decide : 0 < 2)] at hc
    exact hc
  have ha : r.coeff 0 = 0 := by
    rw [hb] at hφr
    simp only [map_zero, zero_mul, add_zero] at hφr
    ext k
    have hc := congrArg (fun q : Polynomial ℚ ↦ q.coeff (2 * k)) hφr
    rw [coeff_expand_mul' (by decide : 0 < 2), Polynomial.coeff_zero] at hc
    rw [Polynomial.coeff_zero]
    exact hc
  have hr0 : r = 0 := by rw [hr_eq, ha, hb, map_zero, zero_mul, add_zero]
  rw [hdiv, hr0, zero_add]
  exact Ideal.mem_span_singleton.mpr ⟨P /ₘ cuspidalCubicPoly, rfl⟩

private lemma coeff_one_cuspidalParamHom (P : Polynomial (Polynomial ℚ)) :
    (cuspidalParamHom P).coeff 1 = 0 := by
  have hdiv := (modByMonic_add_div P cuspidalCubicPoly).symm
  have hdeg : (P %ₘ cuspidalCubicPoly).degree < 2 := by
    have hlt := degree_modByMonic_lt P cuspidalCubicPoly_monic
    rwa [degree_eq_natDegree cuspidalCubicPoly_monic.ne_zero, natDegree_cuspidalCubicPoly] at hlt
  set r := P %ₘ cuspidalCubicPoly
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := eq_C_add_C_mul_X_of_degree_lt_two hdeg
  rw [hdiv, map_add, map_mul, cuspidalParamHom_cuspidalCubicPoly, zero_mul, add_zero, hr_eq,
    map_add, map_mul, cuspidalParamHom_C, cuspidalParamHom_C, cuspidalParamHom_X, coeff_add]
  have hodd : ¬ (2 ∣ 1) := by decide
  have hlt3 : ¬ (3 ≤ 1) := by decide
  rw [coeff_expand (by decide : 0 < 2), coeff_mul_X_pow']
  simp only [hodd, hlt3, ↓reduceIte, add_zero]

private lemma span_cuspidalCubicPoly_le_ker :
    ∀ a ∈ Ideal.span {cuspidalCubicPoly}, cuspidalParamHom a = 0 :=
  fun _ ha ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker cuspidalParamHom)).mpr
    cuspidalParamHom_cuspidalCubicPoly ha

private noncomputable def cuspidalQuotToPoly :
    (Polynomial (Polynomial ℚ) ⧸ Ideal.span {cuspidalCubicPoly}) →+* Polynomial ℚ :=
  Ideal.Quotient.lift (Ideal.span {cuspidalCubicPoly}) cuspidalParamHom
    span_cuspidalCubicPoly_le_ker

private lemma cuspidalQuotToPoly_injective : Function.Injective cuspidalQuotToPoly :=
  RingHom.lift_injective_of_ker_le_ideal (Ideal.span {cuspidalCubicPoly})
    span_cuspidalCubicPoly_le_ker ker_cuspidalParamHom.le

private instance : IsDomain (Polynomial (Polynomial ℚ) ⧸ Ideal.span {cuspidalCubicPoly}) :=
  Function.Injective.isDomain cuspidalQuotToPoly cuspidalQuotToPoly_injective

private lemma not_isIntegrallyClosed_of_cuspidal_injection {S : Type*} [CommRing S] [IsDomain S]
    (ψ : S →+* Polynomial ℚ) (hψ : Function.Injective ψ)
    (xBar yBar : S) (hx_img : ψ xBar = X ^ 2) (hy_img : ψ yBar = X ^ 3)
    (hno_X : ∀ s : S, ψ s ≠ X) : ¬ IsIntegrallyClosed S := by
  intro hIC
  have hx_ne : xBar ≠ 0 := fun h ↦ by
    have h0 : (X ^ 2 : Polynomial ℚ) = 0 := by rw [← hx_img, h, map_zero]
    exact pow_ne_zero 2 X_ne_zero h0
  have hrel : yBar ^ 2 = xBar ^ 3 := hψ <| by
    rw [map_pow, map_pow, hx_img, hy_img]
    ring
  have hxK : algebraMap S (FractionRing S) xBar ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx_ne)
  let t : FractionRing S :=
    algebraMap S (FractionRing S) yBar / algebraMap S (FractionRing S) xBar
  have ht_sq : t ^ 2 = algebraMap S (FractionRing S) xBar := by
    dsimp only [t]
    rw [div_pow, ← map_pow, hrel, map_pow]
    field_simp
  have ht_int : _root_.IsIntegral S t := by
    refine ⟨X ^ 2 - C xBar, monic_X_pow_sub_C xBar (by decide : 2 ≠ 0), ?_⟩
    simp [ht_sq]
  obtain ⟨s, hs⟩ := (IsIntegrallyClosed.isIntegral_iff (x := t)).mp ht_int
  have hsx : s * xBar = yBar := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul, hs]
    exact div_mul_cancel₀ _ hxK
  have hpoly : ψ s * X ^ 2 = X * X ^ 2 := by
    have hm := congrArg ψ hsx
    rw [map_mul, hx_img, hy_img] at hm
    linear_combination hm
  exact hno_X s (mul_right_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : Polynomial ℚ) ≠ 0)) hpoly)

private lemma not_isIntegrallyClosed_cuspidalQuot :
    ¬ IsIntegrallyClosed (Polynomial (Polynomial ℚ) ⧸ Ideal.span {cuspidalCubicPoly}) := by
  refine not_isIntegrallyClosed_of_cuspidal_injection cuspidalQuotToPoly
    cuspidalQuotToPoly_injective
    (Ideal.Quotient.mk _ (C X)) (Ideal.Quotient.mk _ X) ?_ ?_ ?_
  · rw [cuspidalQuotToPoly, Ideal.Quotient.lift_mk, cuspidalParamHom_C, expand_X]
  · rw [cuspidalQuotToPoly, Ideal.Quotient.lift_mk, cuspidalParamHom_X]
  · intro s hs
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hP : cuspidalParamHom P = X := hs
    have hc1 := coeff_one_cuspidalParamHom P
    rw [hP, coeff_X_one] at hc1
    exact one_ne_zero hc1

private lemma one_le_ringKrullDim_of_surjective_field {S : Type*} [CommRing S] [IsDomain S]
    (ev : S →+* ℚ) (hsurj : Function.Surjective ev) {xBar : S} (hx_ne : xBar ≠ 0)
    (hx_ev : ev xBar = 0) : 1 ≤ ringKrullDim S := by
  have hbot_lt : (⊥ : Ideal S) < RingHom.ker ev := by
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ hx_ne ?_
    have hmem : xBar ∈ RingHom.ker ev := RingHom.mem_ker.mpr hx_ev
    rwa [hbot, Ideal.mem_bot] at hmem
  have hdimQ : ringKrullDim (S ⧸ RingHom.ker ev) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
    exact ringKrullDim_eq_zero_of_field ℚ
  have hle := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (p := (⊥ : Ideal S)) hbot_lt
  rw [hdimQ, zero_add, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)] at hle
  exact hle

private lemma one_le_ringKrullDim_cuspidalQuot :
    1 ≤ ringKrullDim (Polynomial (Polynomial ℚ) ⧸ Ideal.span {cuspidalCubicPoly}) := by
  refine one_le_ringKrullDim_of_surjective_field ((evalRingHom 0).comp cuspidalQuotToPoly)
    (fun q ↦ ⟨Ideal.Quotient.mk _ (C (C q)), by
      rw [RingHom.comp_apply, cuspidalQuotToPoly, Ideal.Quotient.lift_mk,
        cuspidalParamHom_C, expand_C, coe_evalRingHom, eval_C]⟩)
    (xBar := Ideal.Quotient.mk _ (C X)) ?_ ?_
  · intro h0
    have himg : cuspidalQuotToPoly (Ideal.Quotient.mk _ (C X)) = X ^ 2 := by
      rw [cuspidalQuotToPoly, Ideal.Quotient.lift_mk, cuspidalParamHom_C, expand_X]
    rw [h0, map_zero] at himg
    exact pow_ne_zero 2 X_ne_zero himg.symm
  · rw [RingHom.comp_apply, cuspidalQuotToPoly, Ideal.Quotient.lift_mk,
      cuspidalParamHom_C, expand_X, coe_evalRingHom, eval_pow, eval_X, zero_pow (by decide)]

/-- The principal ideal sheaf on $\mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X][Y]$
cutting out the cuspidal cubic curve $Y^2 - X^3 = 0$. -/
noncomputable def cuspidalCubicIdealSheaf :
    (Spec (.of (Polynomial (Polynomial ℚ)))).IdealSheafData :=
  ofIdealTop (Ideal.span
    {(Scheme.ΓSpecIso (.of (Polynomial (Polynomial ℚ)))).inv cuspidalCubicPoly})

/-- Unfolding formula for `cuspidalCubicIdealSheaf`. -/
theorem cuspidalCubicIdealSheaf_def :
    cuspidalCubicIdealSheaf =
      ofIdealTop (Ideal.span
        {(Scheme.ΓSpecIso (.of (Polynomial (Polynomial ℚ)))).inv cuspidalCubicPoly}) :=
  (rfl)

/-- The cuspidal cubic $Y^2 - X^3 = 0$ defines an effective Cartier divisor on
$\mathbb{A}^2_{\mathbb{Q}}$. -/
theorem isEffectiveCartier_cuspidalCubicIdealSheaf :
    cuspidalCubicIdealSheaf.IsEffectiveCartier := by
  let R := CommRingCat.of (Polynomial (Polynomial ℚ))
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hreg : IsSMulRegular Γ(Spec R, ⊤) ((Scheme.ΓSpecIso R).inv cuspidalCubicPoly) := by
    refine (TauCeti.isSMulRegular_map_iff e ((Scheme.ΓSpecIso R).inv cuspidalCubicPoly)).mp ?_
    have heq : e ((Scheme.ΓSpecIso R).inv cuspidalCubicPoly) = cuspidalCubicPoly :=
      e.apply_symm_apply cuspidalCubicPoly
    rw [heq]
    exact IsSMulRegular.of_ne_zero cuspidalCubicPoly_monic.ne_zero
  exact isEffectiveCartier_ofIdealTop_span_singleton _ fun U ↦
    (isAffineOpen_top (Spec R)).isSMulRegular_map le_top hreg

/-- The cuspidal cubic ideal sheaf on $\mathbb{A}^2_{\mathbb{Q}}$ is a proper ideal sheaf
(`≠ ⊤`). -/
theorem cuspidalCubicIdealSheaf_ne_top : cuspidalCubicIdealSheaf ≠ ⊤ := by
  intro htop
  let R := CommRingCat.of (Polynomial (Polynomial ℚ))
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hspan : Ideal.span {(Scheme.ΓSpecIso R).inv cuspidalCubicPoly} = ⊤ := by
    have h := congrArg (fun I : (Spec R).IdealSheafData ↦
      I.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩) htop
    dsimp [R] at h ⊢
    simpa [cuspidalCubicIdealSheaf_def] using h
  have hu : IsUnit ((Scheme.ΓSpecIso R).inv cuspidalCubicPoly) :=
    Ideal.span_singleton_eq_top.mp hspan
  have hu' : IsUnit (e ((Scheme.ΓSpecIso R).inv cuspidalCubicPoly)) := hu.map e
  exact not_isUnit_cuspidalCubicPoly ((e.apply_symm_apply cuspidalCubicPoly) ▸ hu')

/-- The closed subscheme cut out by `cuspidalCubicIdealSheaf` is nonempty. -/
instance instNonemptySubschemeCuspidalCubicIdealSheaf :
    Nonempty cuspidalCubicIdealSheaf.subscheme :=
  nonempty_subscheme_iff_ne_top.mpr cuspidalCubicIdealSheaf_ne_top

/-- The closed subscheme of the cuspidal cubic on $\mathbb{A}^2_{\mathbb{Q}}$ is a Cohen–Macaulay
scheme, by Cohen–Macaulay descent from the regular scheme $\mathbb{A}^2_{\mathbb{Q}}$. -/
theorem isCohenMacaulay_subscheme_cuspidalCubicIdealSheaf :
    cuspidalCubicIdealSheaf.subscheme.IsCohenMacaulay :=
  isEffectiveCartier_cuspidalCubicIdealSheaf.isCohenMacaulay_subscheme

/-- The affine plane $\mathrm{Spec}\,\mathbb{Q}[X][Y]$ has topological Krull dimension `2`. -/
theorem topologicalKrullDim_spec_poly_poly_rat :
    topologicalKrullDim (Spec (.of (Polynomial (Polynomial ℚ)))) = 2 := by
  change topologicalKrullDim (PrimeSpectrum (Polynomial (Polynomial ℚ))) = 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add]
  rfl

private lemma isAffineOpen_top_cuspidalSubscheme :
    IsAffineOpen (⊤ : cuspidalCubicIdealSheaf.subscheme.Opens) :=
  (isAffineOpen_top (Spec (.of (Polynomial (Polynomial ℚ))))).preimage
    cuspidalCubicIdealSheaf.subschemeι

private noncomputable def cuspidalSubschemeGlobalRingEquiv :
    Γ(cuspidalCubicIdealSheaf.subscheme, ⊤) ≃+*
      Polynomial (Polynomial ℚ) ⧸ Ideal.span {cuspidalCubicPoly} := by
  let R := CommRingCat.of (Polynomial (Polynomial ℚ))
  let Utop : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top (Spec R)⟩
  let e₂ : Γ(cuspidalCubicIdealSheaf.subscheme, ⊤) ≃+*
      Γ(Spec R, Utop) ⧸ cuspidalCubicIdealSheaf.ideal Utop :=
    (cuspidalCubicIdealSheaf.subschemeObjIso Utop).commRingCatIsoToRingEquiv
  let eR : Γ(Spec R, Utop) ≃+* Polynomial (Polynomial ℚ) :=
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hideal : (cuspidalCubicIdealSheaf.ideal Utop).map eR.toRingHom =
      Ideal.span {cuspidalCubicPoly} := by
    have hU : cuspidalCubicIdealSheaf.ideal Utop =
        Ideal.span {(Scheme.ΓSpecIso R).inv cuspidalCubicPoly} := by
      dsimp [R, Utop]
      simp [cuspidalCubicIdealSheaf_def]
    rw [hU, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (eR.apply_symm_apply cuspidalCubicPoly)
  exact e₂.trans (Ideal.quotientEquiv _ _ eR hideal.symm)

/-- The cuspidal cubic curve $V(Y^2 - X^3) \subseteq \mathbb{A}^2_{\mathbb{Q}}$ has topological
Krull dimension `1`. -/
theorem topologicalKrullDim_subscheme_cuspidalCubicIdealSheaf :
    topologicalKrullDim cuspidalCubicIdealSheaf.subscheme = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := isEffectiveCartier_cuspidalCubicIdealSheaf.topologicalKrullDim_subscheme_add_one_le
    rw [topologicalKrullDim_spec_poly_poly_rat] at hle
    cases hd : topologicalKrullDim cuspidalCubicIdealSheaf.subscheme using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe d =>
      cases d using ENat.recTopCoe with
      | top =>
        rw [hd] at hle
        exact absurd hle (by decide)
      | coe k =>
        rw [hd] at hle
        change (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) at hle
        rw [WithBot.coe_le_coe, Nat.cast_le] at hle
        have hk : k ≤ 1 := by omega
        exact WithBot.coe_le_coe.mpr (by exact_mod_cast hk)
  · have hA := isAffineOpen_top_cuspidalSubscheme
    have : IsOpenImmersion hA.fromSpec := hA.isOpenImmersion_fromSpec
    have hsurj : Function.Surjective hA.fromSpec := fun y ↦
      hA.range_fromSpec.ge (Set.mem_univ y)
    rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (ι := PUnit.{1})
      (fun _ ↦ hA.fromSpec) (fun _ ↦ hA.fromSpec.isOpenEmbedding)
      (fun y ↦ ⟨PUnit.unit, hsurj y⟩), iSup_const]
    change 1 ≤ topologicalKrullDim (PrimeSpectrum Γ(cuspidalCubicIdealSheaf.subscheme, ⊤))
    have hdim_eq : ringKrullDim Γ(cuspidalCubicIdealSheaf.subscheme, ⊤) =
        ringKrullDim (Polynomial (Polynomial ℚ) ⧸ Ideal.span {cuspidalCubicPoly}) :=
      ringKrullDim_eq_of_ringEquiv cuspidalSubschemeGlobalRingEquiv
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdim_eq]
    exact one_le_ringKrullDim_cuspidalQuot

/-- Exact global dimension drop $\dim D + 1 = \dim \mathbb{A}^2_{\mathbb{Q}}$ witnessed by the
cuspidal cubic effective Cartier divisor. -/
theorem topologicalKrullDim_subscheme_cuspidalCubicIdealSheaf_add_one :
    topologicalKrullDim cuspidalCubicIdealSheaf.subscheme + 1 =
      topologicalKrullDim (Spec (.of (Polynomial (Polynomial ℚ)))) := by
  rw [topologicalKrullDim_subscheme_cuspidalCubicIdealSheaf, topologicalKrullDim_spec_poly_poly_rat]
  rfl

/-- **The cuspidal cubic effective Cartier divisor is singular (not regular).** Although
`cuspidalCubicIdealSheaf.subscheme` is a one-dimensional Cohen–Macaulay effective Cartier divisor on
the regular scheme $\mathbb{A}^2_{\mathbb{Q}}$, it is not a regular scheme because its coordinate
domain $\mathbb{Q}[X, Y]/(Y^2 - X^3)$ is not integrally closed. -/
theorem not_isRegular_subscheme_cuspidalCubicIdealSheaf :
    ¬ TauCeti.AlgebraicGeometry.IsRegular cuspidalCubicIdealSheaf.subscheme := by
  intro hreg
  have : TauCeti.AlgebraicGeometry.IsNormalScheme cuspidalCubicIdealSheaf.subscheme :=
    TauCeti.AlgebraicGeometry.IsRegular.isNormal
  let e := cuspidalSubschemeGlobalRingEquiv
  have : IsDomain Γ(cuspidalCubicIdealSheaf.subscheme, ⊤) :=
    e.toMulEquiv.isDomain _
  have hIC : IsIntegrallyClosed Γ(cuspidalCubicIdealSheaf.subscheme, ⊤) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen
      isAffineOpen_top_cuspidalSubscheme
  exact not_isIntegrallyClosed_cuspidalQuot (.of_equiv e)

end CuspidalCubicWitness

end AlgebraicGeometry.Scheme.IdealSheafData
