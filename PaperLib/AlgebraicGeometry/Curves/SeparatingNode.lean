module

public import PaperLib.AlgebraicGeometry.RiemannRoch.Curve.Cohomology
public import TauCeti.AlgebraicGeometry.Cohomology.Skyscraper
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Separating-Node Retraction Gluing and Inaba's Linear-System Rank Formula

Develops cohomological linear-system rank on `LineBundleClass`, retraction gluing across a
separating node, smooth-point residue drop, and Inaba's exact separating-node rank formula on
schemes over a field `k`, together with active `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

* `LineBundleClass.linearSystemRank`, `LineBundleClass.linearSystemRank_def`,
  `LineBundleClass.linearSystemRank_mk`, `LineBundleClass.linearSystemRank_add_one`,
  `LineBundleClass.neg_one_le_linearSystemRank`, `LineBundleClass.linearSystemRank_nonneg_iff`,
  `LineBundleClass.linearSystemRank_mk_nonneg_iff_nontrivial`,
  `LineBundleClass.linearSystemRank_one_projectiveLine`.
* `LineBundleClass.retractionGlue`, `LineBundleClass.retractionGlue_def`,
  `LineBundleClass.retractionGlue_one_one`, `LineBundleClass.retractionGlue_mul`,
  `LineBundleClass.pullback_retractionGlue_left`, `LineBundleClass.pullback_retractionGlue_right`,
  `LineBundleClass.exists_pullback_eq_of_retractions`,
  `LineBundleClass.intersectionNumber_comp_pullback`,
  `LineBundleClass.intersectionNumber_retractionGlue_left`,
  `LineBundleClass.intersectionNumber_retractionGlue_right`.
* `linearSystemRank_exact_pair_sub`, `linearSystemRank_sub_point_eq_of_shortExact`,
  `LineBundleClass.linearSystemRank_separatingNode_of_shortExact`.
* `linearSystemRank_exact_pair_sub_witness_zero`,
  `linearSystemRank_exact_pair_sub_witness_nonzero`, `retractionGlue_projectiveLine_witness`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Order TopologicalSpace
open Module (finrank)
open TauCeti TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

/-! ### Section 1: Linear-system rank of a line-bundle class -/

namespace LineBundleClass

section LinearSystemRank

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The algebraic linear-system rank (projective dimension of global sections)
$r(L) := \dim_k H^0(X, L) - 1 \in \mathbb{Z}$ of an isomorphism class `L : LineBundleClass X`
on a scheme `X` over a field `k`.

To guard Mathlib's totalized `Module.finrank` default (`0` on infinite-dimensional spaces),
theorems translating `linearSystemRank` into section nonvanishing or exact-sequence identities
require explicit `FiniteDimensional k (Cohomology _ 0)` hypotheses. -/
def linearSystemRank (L : LineBundleClass X) : ℤ :=
  (finrankCohomologyZero k L : ℤ) - 1

/-- Definitional unfolding of `LineBundleClass.linearSystemRank`. -/
lemma linearSystemRank_def (L : LineBundleClass X) :
    linearSystemRank k L = (finrankCohomologyZero k L : ℤ) - 1 :=
  rfl

/-- Evaluating `linearSystemRank` on the class `[ℒ]` yields $\dim_k H^0(X, \mathcal{L}) - 1$. -/
@[simp, grind =]
lemma linearSystemRank_mk (ℒ : InvertibleSheaf X) :
    linearSystemRank k (mk ℒ) = (finrank k (Cohomology ℒ.obj 0) : ℤ) - 1 := by
  rw [linearSystemRank_def, finrankCohomologyZero_mk]

/-- Adding `1` to `linearSystemRank k L` recovers `(finrankCohomologyZero k L : ℤ)`. -/
@[simp, grind =]
lemma linearSystemRank_add_one (L : LineBundleClass X) :
    linearSystemRank k L + 1 = (finrankCohomologyZero k L : ℤ) :=
  sub_add_cancel _ 1

/-- Every line-bundle class satisfies $-1 \le r(L)$. -/
theorem neg_one_le_linearSystemRank (L : LineBundleClass X) : -1 ≤ linearSystemRank k L := by
  rw [linearSystemRank_def]
  have hnn : (0 : ℤ) ≤ finrankCohomologyZero k L := Int.natCast_nonneg _
  omega

/-- A line-bundle class has nonnegative linear-system rank if and only if its zeroth cohomology
dimension `finrankCohomologyZero k L` is positive. -/
@[grind =]
theorem linearSystemRank_nonneg_iff (L : LineBundleClass X) :
    0 ≤ linearSystemRank k L ↔ 0 < finrankCohomologyZero k L := by
  rw [linearSystemRank_def]; omega

/-- For an invertible sheaf `ℒ` with finite-dimensional `H⁰(X, ℒ)`, the linear-system rank
`linearSystemRank k (mk ℒ)` is nonnegative if and only if `H⁰(X, ℒ)` is nontrivial. -/
theorem linearSystemRank_mk_nonneg_iff_nontrivial (ℒ : InvertibleSheaf X)
    [FiniteDimensional k (Cohomology ℒ.obj 0)] :
    0 ≤ linearSystemRank k (mk ℒ) ↔ Nontrivial (Cohomology ℒ.obj 0) := by
  rw [linearSystemRank_nonneg_iff, finrankCohomologyZero_mk, Module.finrank_pos_iff]

/-- On the projective line $\mathbb{P}^1_k$, the trivial line-bundle class `1` has linear-system
rank `0`. -/
@[simp, grind =]
theorem linearSystemRank_one_projectiveLine :
    linearSystemRank k (1 : LineBundleClass (projectiveLine k)) = 0 := by
  rw [linearSystemRank_def, finrankCohomologyZero_one,
    (projectiveLine.cohomologyZeroTrivialLinearEquiv k).finrank_eq, Module.finrank_self]
  norm_num

end LinearSystemRank

/-! ### Section 2: Retraction gluing of line-bundle classes -/

section RetractionGluing

variable {X X₁ X₂ : Scheme.{u}}

/-- Gluing two line-bundle classes `L₁ : LineBundleClass X₁` and `L₂ : LineBundleClass X₂` along
a pair of morphisms `p₁ : X ⟶ X₁` and `p₂ : X ⟶ X₂` via `p₁^* L₁ ⊗ p₂^* L₂`. When `X = X₁ ∪ X₂`
meets at a separating node `p` and `p_i : X ⟶ X_i` retracts `X` onto `X_i` while contracting the
other piece to `p`, this produces a line-bundle class on `X` restricting to `L₁` and `L₂`. -/
def retractionGlue (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) : LineBundleClass X :=
  pullback p₁ L₁ * pullback p₂ L₂

/-- Definitional unfolding of `LineBundleClass.retractionGlue`. -/
lemma retractionGlue_def (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) :
    retractionGlue p₁ p₂ L₁ L₂ = pullback p₁ L₁ * pullback p₂ L₂ :=
  rfl

/-- Retraction gluing of trivial classes is trivial. -/
@[simp, grind =]
lemma retractionGlue_one_one (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂) :
    retractionGlue p₁ p₂ 1 1 = 1 := by
  rw [retractionGlue_def, pullback_one, pullback_one, mul_one]

/-- Retraction gluing is multiplicative in both line-bundle arguments. -/
lemma retractionGlue_mul (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (L₁ M₁ : LineBundleClass X₁) (L₂ M₂ : LineBundleClass X₂) :
    retractionGlue p₁ p₂ (L₁ * M₁) (L₂ * M₂) =
      retractionGlue p₁ p₂ L₁ L₂ * retractionGlue p₁ p₂ M₁ M₂ := by
  rw [retractionGlue_def, retractionGlue_def, retractionGlue_def, pullback_mul, pullback_mul]
  ac_rfl

/-- Left restriction of `retractionGlue`: if `ι₁ ≫ p₁ = 𝟙 X₁` and `ι₁ ≫ p₂` factors through a
scheme `T` all of whose points specialize to a single point `t` (for example, `Spec κ(p)`), then
`pullback ι₁ (retractionGlue p₁ p₂ L₁ L₂) = L₁`. -/
theorem pullback_retractionGlue_left (ι₁ : X₁ ⟶ X) (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (h₁ : ι₁ ≫ p₁ = 𝟙 X₁) {T : Scheme.{u}} (c : X₁ ⟶ T) (j : T ⟶ X₂)
    (w : ι₁ ≫ p₂ = c ≫ j) {t : T} (ht : ∀ y : T, y ⤳ t)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) :
    pullback ι₁ (retractionGlue p₁ p₂ L₁ L₂) = L₁ := by
  rw [retractionGlue_def, pullback_mul, pullback_comp, h₁, pullback_id, pullback_comp, w,
    ← pullback_comp, eq_one_of_forall_specializes ht (pullback j L₂), pullback_one, mul_one]

/-- Right restriction of `retractionGlue`: if `ι₂ ≫ p₂ = 𝟙 X₂` and `ι₂ ≫ p₁` factors through a
scheme `T` all of whose points specialize to a single point `t`, then
`pullback ι₂ (retractionGlue p₁ p₂ L₁ L₂) = L₂`. -/
theorem pullback_retractionGlue_right (ι₂ : X₂ ⟶ X) (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (h₂ : ι₂ ≫ p₂ = 𝟙 X₂) {T : Scheme.{u}} (c : X₂ ⟶ T) (j : T ⟶ X₁)
    (w : ι₂ ≫ p₁ = c ≫ j) {t : T} (ht : ∀ y : T, y ⤳ t)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) :
    pullback ι₂ (retractionGlue p₁ p₂ L₁ L₂) = L₂ := by
  rw [retractionGlue_def, pullback_mul, pullback_comp, w, ← pullback_comp,
    eq_one_of_forall_specializes ht (pullback j L₁), pullback_one, one_mul,
    pullback_comp, h₂, pullback_id]

/-- **Existence of glued line-bundle classes from retractions**: given inclusions `ι₁ : X₁ ⟶ X`,
`ι₂ : X₂ ⟶ X` and retractions `p₁ : X ⟶ X₁`, `p₂ : X ⟶ X₂` whose cross-composites factor through
local schemes `T₁`, `T₂` (all points specializing to `t₁`, `t₂`), any pair `(L₁, L₂)` lifts to a
line-bundle class `L` on `X` pulling back to `L₁` and `L₂`. -/
theorem exists_pullback_eq_of_retractions (ι₁ : X₁ ⟶ X) (ι₂ : X₂ ⟶ X)
    (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂) (h₁ : ι₁ ≫ p₁ = 𝟙 X₁) (h₂ : ι₂ ≫ p₂ = 𝟙 X₂)
    {T₁ T₂ : Scheme.{u}} (c₁ : X₁ ⟶ T₁) (j₂ : T₁ ⟶ X₂) (w₁ : ι₁ ≫ p₂ = c₁ ≫ j₂)
    {t₁ : T₁} (ht₁ : ∀ y : T₁, y ⤳ t₁)
    (c₂ : X₂ ⟶ T₂) (j₁ : T₂ ⟶ X₁) (w₂ : ι₂ ≫ p₁ = c₂ ≫ j₁)
    {t₂ : T₂} (ht₂ : ∀ y : T₂, y ⤳ t₂)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) :
    ∃ L : LineBundleClass X, pullback ι₁ L = L₁ ∧ pullback ι₂ L = L₂ :=
  ⟨retractionGlue p₁ p₂ L₁ L₂,
    pullback_retractionGlue_left ι₁ p₁ p₂ h₁ c₁ j₂ w₁ ht₁ L₁ L₂,
    pullback_retractionGlue_right ι₂ p₁ p₂ h₂ c₂ j₁ w₂ ht₂ L₁ L₂⟩

/-- **Intersection number along a composite inclusion**: the intersection number of a line-bundle
class `L` on `X` with a curve `C` mapped via `j ≫ ι : C ⟶ X₁ ⟶ X` equals the intersection number
of `pullback ι L` with `j : C ⟶ X₁`. -/
theorem intersectionNumber_comp_pullback (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] (j : C ⟶ X₁) (ι : X₁ ⟶ X) (L : LineBundleClass X) :
    intersectionNumber k (j ≫ ι) L = intersectionNumber k j (pullback ι L) :=
  (intersectionNumber_pullback k j ι L).symm

/-- Intersection numbers on components of `X₁` are preserved by `retractionGlue`. -/
theorem intersectionNumber_retractionGlue_left (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] (j : C ⟶ X₁) (ι₁ : X₁ ⟶ X) (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (h₁ : ι₁ ≫ p₁ = 𝟙 X₁) {T : Scheme.{u}} (c : X₁ ⟶ T) (q : T ⟶ X₂)
    (w : ι₁ ≫ p₂ = c ≫ q) {t : T} (ht : ∀ y : T, y ⤳ t)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) :
    intersectionNumber k (j ≫ ι₁) (retractionGlue p₁ p₂ L₁ L₂) = intersectionNumber k j L₁ := by
  rw [intersectionNumber_comp_pullback,
    pullback_retractionGlue_left ι₁ p₁ p₂ h₁ c q w ht L₁ L₂]

/-- Intersection numbers on components of `X₂` are preserved by `retractionGlue`. -/
theorem intersectionNumber_retractionGlue_right (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] (j : C ⟶ X₂) (ι₂ : X₂ ⟶ X) (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂)
    (h₂ : ι₂ ≫ p₂ = 𝟙 X₂) {T : Scheme.{u}} (c : X₂ ⟶ T) (q : T ⟶ X₁)
    (w : ι₂ ≫ p₁ = c ≫ q) {t : T} (ht : ∀ y : T, y ⤳ t)
    (L₁ : LineBundleClass X₁) (L₂ : LineBundleClass X₂) :
    intersectionNumber k (j ≫ ι₂) (retractionGlue p₁ p₂ L₁ L₂) = intersectionNumber k j L₂ := by
  rw [intersectionNumber_comp_pullback,
    pullback_retractionGlue_right ι₂ p₁ p₂ h₂ c q w ht L₁ L₂]

end RetractionGluing

end LineBundleClass

/-! ### Section 3: Inaba's separating-node rank formula and smooth-point residue drop -/

section ExactRankFormulas

private lemma finrank_add_ite_eq_of_exact_finrank_one
    {k : Type*} [Field k] {H M V : Type*}
    [AddCommGroup H] [Module k H]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hV : finrank k V = 1) {φ : H →ₗ[k] M} (hφ : Function.Injective φ)
    {ψ : M →ₗ[k] V} [Decidable (ψ = 0)] (hex : Function.Exact φ ψ) :
    finrank k H + (if ψ = 0 then 0 else 1) = finrank k M := by
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.exact_iff.mp hex, LinearMap.finrank_range_of_inj hφ] at hrn
  split_ifs with hψ
  · have hr0 : finrank k (LinearMap.range ψ) = 0 := by
      rw [hψ, LinearMap.range_zero, finrank_bot]
    omega
  · have hle : finrank k (LinearMap.range ψ) ≤ 1 := hV ▸ Submodule.finrank_le _
    have hne : ∃ m : M, ψ m ≠ 0 := by
      by_contra! hall
      exact hψ (LinearMap.ext fun m ↦ hall m)
    obtain ⟨m, hm⟩ := hne
    have hnt : Nontrivial (LinearMap.range ψ) :=
      ⟨⟨⟨ψ m, LinearMap.mem_range_self ψ m⟩, 0, fun heq ↦ hm (congrArg Subtype.val heq)⟩⟩
    have hpos : 0 < finrank k (LinearMap.range ψ) := Module.finrank_pos_iff.mpr hnt
    omega

/-- **Exact pair-difference linear-system rank formula** (linear-algebra core of Inaba's lemma):
given finite-dimensional `k`-vector spaces `H`, `H₁`, `H₂`, `V` with `dim_k V = 1`, an injective
linear map `φ : H →ₗ[k] H₁ × H₂`, and evaluation maps `ev₁ : H₁ →ₗ[k] V`, `ev₂ : H₂ →ₗ[k] V`
such that `0 → H → H₁ × H₂ → V` is exact at `H₁ × H₂` for `(s₁, s₂) ↦ ev₁ s₁ - ev₂ s₂`, the
projective dimensions satisfy
$$(\dim_k H - 1) = (\dim_k H_1 - 1) + (\dim_k H_2 - 1)
  + \mathbf{1}_{\mathrm{ev}_1 = 0 \wedge \mathrm{ev}_2 = 0}.$$ -/
theorem linearSystemRank_exact_pair_sub
    {k : Type*} [Field k] {H H₁ H₂ V : Type*}
    [AddCommGroup H] [Module k H]
    [AddCommGroup H₁] [Module k H₁] [FiniteDimensional k H₁]
    [AddCommGroup H₂] [Module k H₂] [FiniteDimensional k H₂]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hV : finrank k V = 1) {φ : H →ₗ[k] H₁ × H₂} (hφ : Function.Injective φ)
    {ev₁ : H₁ →ₗ[k] V} {ev₂ : H₂ →ₗ[k] V} [Decidable (ev₁ = 0 ∧ ev₂ = 0)]
    (hex : Function.Exact φ (ev₁.comp (LinearMap.fst k H₁ H₂) - ev₂.comp (LinearMap.snd k H₁ H₂))) :
    ((finrank k H : ℤ) - 1) =
      ((finrank k H₁ : ℤ) - 1) + ((finrank k H₂ : ℤ) - 1) +
        (if ev₁ = 0 ∧ ev₂ = 0 then 1 else 0) := by
  classical
  let ψ : H₁ × H₂ →ₗ[k] V :=
    ev₁.comp (LinearMap.fst k H₁ H₂) - ev₂.comp (LinearMap.snd k H₁ H₂)
  have hψ_iff : ψ = 0 ↔ ev₁ = 0 ∧ ev₂ = 0 := by
    refine ⟨fun h ↦ ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ by simp [ψ, h1, h2]⟩
    · simpa [ψ] using LinearMap.congr_fun h (x, (0 : H₂))
    · simpa [ψ] using LinearMap.congr_fun h ((0 : H₁), y)
  have hdim := finrank_add_ite_eq_of_exact_finrank_one hV hφ (ψ := ψ) hex
  rw [Module.finrank_prod] at hdim
  split_ifs with hev
  · have hψ0 : ψ = 0 := hψ_iff.mpr hev
    simp only [hψ0, ↓reduceIte, add_zero] at hdim
    omega
  · have hψne : ψ ≠ 0 := mt hψ_iff.mp hev
    simp only [hψne, ↓reduceIte] at hdim
    omega

/-- **Smooth-point residue drop from a short exact sequence**: given a short exact sequence
`0 → L' → L → κ(p)_p → 0` of `𝒪_X`-modules at a `k`-rational point `p : X` (`residueDegree p = 1`)
with finite-dimensional `H⁰(X, L)`, the linear-system rank drops by `0` if the
evaluation map `H⁰(X, L) → H⁰(X, κ(p)_p)` vanishes and by `1` otherwise. -/
theorem linearSystemRank_sub_point_eq_of_shortExact (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {L' L : InvertibleSheaf X} {p : X}
    (hp : (X ↘ Spec (.of k)).residueDegree p = 1)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hX₁ : S.X₁ = L'.obj) (hX₂ : S.X₂ = L.obj) (hX₃ : S.X₃ = Scheme.skyscraperResidueField p)
    [FiniteDimensional k (Cohomology L.obj 0)]
    [Decidable (Scheme.Modules.cohomologyMapBaseLinear k X S.g 0 = 0)] :
    LineBundleClass.linearSystemRank k (LineBundleClass.mk L') =
      LineBundleClass.linearSystemRank k (LineBundleClass.mk L) -
        (if Scheme.Modules.cohomologyMapBaseLinear k X S.g 0 = 0 then 0 else 1) := by
  have hp_ne : (X ↘ Spec (.of k)).residueDegree p ≠ 0 := hp ▸ one_ne_zero
  have : FiniteDimensional k (Cohomology (Scheme.skyscraperResidueField p) 0) :=
    Scheme.finiteDimensional_cohomology_skyscraperResidueField k hp_ne 0
  let e₁ : Cohomology S.X₁ 0 ≃ₗ[k] Cohomology L'.obj 0 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso hX₁) 0
  let e₂ : Cohomology S.X₂ 0 ≃ₗ[k] Cohomology L.obj 0 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso hX₂) 0
  let e₃ : Cohomology S.X₃ 0 ≃ₗ[k] Cohomology (Scheme.skyscraperResidueField p) 0 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso hX₃) 0
  have : FiniteDimensional k (Cohomology S.X₂ 0) := Module.Finite.equiv e₂.symm
  have : FiniteDimensional k (Cohomology S.X₃ 0) := Module.Finite.equiv e₃.symm
  have hV : finrank k (Cohomology S.X₃ 0) = 1 := by
    rw [e₃.finrank_eq, (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X _).finrank_eq,
      Scheme.finrank_cohomology_zero_skyscraperResidueField, hp]
  have hinj : Function.Injective (Scheme.Modules.cohomologyMapBaseLinear k X S.f 0) := by
    have := hS.mono_f
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.cohomologyMap_injective S.f
  have hex : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k X S.f 0)
      (Scheme.Modules.cohomologyMapBaseLinear k X S.g 0) := by
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 0
  have hdim := finrank_add_ite_eq_of_exact_finrank_one hV hinj hex
  rw [e₁.finrank_eq, e₂.finrank_eq] at hdim
  rw [LineBundleClass.linearSystemRank_mk, LineBundleClass.linearSystemRank_mk]
  split_ifs at hdim ⊢ <;> omega

namespace LineBundleClass

/-- **Inaba's separating-node rank formula**: given a short exact sequence
`0 → L → S.X₂ → κ(p)_p → 0` at a `k`-rational separating node `p` (`residueDegree p = 1`),
a `k`-linear identification `e₂ : H⁰(X, S.X₂) ≃ₗ[k] H⁰(X₁, L₁) × H⁰(X₂, L₂)`, and evaluation
maps `ev₁`, `ev₂` whose difference represents `H⁰(S.g)` under `e₂`, the linear-system rank satisfies
$$r_X(L) = r_{X_1}(L_1) + r_{X_2}(L_2) + \mathbf{1}_{\mathrm{ev}_1 = 0 \wedge \mathrm{ev}_2 = 0}.$$
-/
theorem linearSystemRank_separatingNode_of_shortExact (k : Type u) [Field k]
    {X X₁ X₂ : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over X₁ (Spec (.of k))]
    [Scheme.Over X₂ (Spec (.of k))]
    {L : InvertibleSheaf X} {L₁ : InvertibleSheaf X₁} {L₂ : InvertibleSheaf X₂}
    {p : X} (hp : (X ↘ Spec (.of k)).residueDegree p = 1)
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hX₁ : S.X₁ = L.obj) (hX₃ : S.X₃ = Scheme.skyscraperResidueField p)
    (e₂ : Cohomology S.X₂ 0 ≃ₗ[k] Cohomology L₁.obj 0 × Cohomology L₂.obj 0)
    (ev₁ : Cohomology L₁.obj 0 →ₗ[k] Cohomology S.X₃ 0)
    (ev₂ : Cohomology L₂.obj 0 →ₗ[k] Cohomology S.X₃ 0)
    (hev : (Scheme.Modules.cohomologyMapBaseLinear k X S.g 0).comp e₂.symm.toLinearMap =
      ev₁.comp (LinearMap.fst k (Cohomology L₁.obj 0) (Cohomology L₂.obj 0)) -
        ev₂.comp (LinearMap.snd k (Cohomology L₁.obj 0) (Cohomology L₂.obj 0)))
    [FiniteDimensional k (Cohomology L₁.obj 0)]
    [FiniteDimensional k (Cohomology L₂.obj 0)]
    [Decidable (ev₁ = 0 ∧ ev₂ = 0)] :
    linearSystemRank k (mk L) =
      linearSystemRank k (mk L₁) + linearSystemRank k (mk L₂) +
        (if ev₁ = 0 ∧ ev₂ = 0 then 1 else 0) := by
  have hp_ne : (X ↘ Spec (.of k)).residueDegree p ≠ 0 := hp ▸ one_ne_zero
  have : FiniteDimensional k (Cohomology (Scheme.skyscraperResidueField p) 0) :=
    Scheme.finiteDimensional_cohomology_skyscraperResidueField k hp_ne 0
  let e₁ : Cohomology S.X₁ 0 ≃ₗ[k] Cohomology L.obj 0 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso hX₁) 0
  let e₃ : Cohomology S.X₃ 0 ≃ₗ[k] Cohomology (Scheme.skyscraperResidueField p) 0 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eqToIso hX₃) 0
  have : FiniteDimensional k (Cohomology S.X₃ 0) := Module.Finite.equiv e₃.symm
  have hV : finrank k (Cohomology S.X₃ 0) = 1 := by
    rw [e₃.finrank_eq, (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X _).finrank_eq,
      Scheme.finrank_cohomology_zero_skyscraperResidueField, hp]
  have hf_inj : Function.Injective (Scheme.Modules.cohomologyMapBaseLinear k X S.f 0) := by
    have := hS.mono_f
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.cohomologyMap_injective S.f
  have hex₀ : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k X S.f 0)
      (Scheme.Modules.cohomologyMapBaseLinear k X S.g 0) := by
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 0
  let φ : Cohomology L.obj 0 →ₗ[k] Cohomology L₁.obj 0 × Cohomology L₂.obj 0 :=
    e₂.toLinearMap.comp
      ((Scheme.Modules.cohomologyMapBaseLinear k X S.f 0).comp e₁.symm.toLinearMap)
  have hφ_inj : Function.Injective φ :=
    e₂.injective.comp (hf_inj.comp e₁.symm.injective)
  have hφ_ex : Function.Exact φ
      (ev₁.comp (LinearMap.fst k (Cohomology L₁.obj 0) (Cohomology L₂.obj 0)) -
        ev₂.comp (LinearMap.snd k (Cohomology L₁.obj 0) (Cohomology L₂.obj 0))) := by
    rw [← hev]
    intro y
    change (Scheme.Modules.cohomologyMapBaseLinear k X S.g 0) (e₂.symm y) = 0 ↔
      y ∈ Set.range (fun z ↦ e₂ (Scheme.Modules.cohomologyMapBaseLinear k X S.f 0 (e₁.symm z)))
    rw [hex₀ (e₂.symm y)]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨e₁ x, by simp [hx]⟩
    · rintro ⟨z, hz⟩; exact ⟨e₁.symm z, e₂.injective (by simpa using hz)⟩
  rw [linearSystemRank_mk, linearSystemRank_mk, linearSystemRank_mk]
  exact linearSystemRank_exact_pair_sub hV hφ_inj hφ_ex

end LineBundleClass

end ExactRankFormulas

/-! ### Section 4: Active `[Nontrivial]` witnesses over `ℚ` -/

section Witnesses

/-- Active `[Nontrivial]` witness for the `+1` branch (`ev₁ = 0 ∧ ev₂ = 0`) of
`linearSystemRank_exact_pair_sub` over `ℚ`: taking `H₁ = ℚ`, `H₂ = ℚ`, `H = ℚ × ℚ`, `V = ℚ`
with `φ = id` and `ev₁ = ev₂ = 0` yields `r(H) = 1 = 0 + 0 + 1`. -/
theorem linearSystemRank_exact_pair_sub_witness_zero :
    Nontrivial (ℚ × ℚ) ∧ Nontrivial ℚ ∧
      ∃ (φ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) (ev₁ ev₂ : ℚ →ₗ[ℚ] ℚ),
        Function.Injective φ ∧
        Function.Exact φ (ev₁.comp (LinearMap.fst ℚ ℚ ℚ) - ev₂.comp (LinearMap.snd ℚ ℚ ℚ)) ∧
        (ev₁ = 0 ∧ ev₂ = 0) ∧
        ((finrank ℚ (ℚ × ℚ) : ℤ) - 1) =
          ((finrank ℚ ℚ : ℤ) - 1) + ((finrank ℚ ℚ : ℤ) - 1) + 1 ∧
        ((finrank ℚ (ℚ × ℚ) : ℤ) - 1) = 1 := by
  classical
  refine ⟨inferInstance, inferInstance, LinearMap.id, 0, 0, Function.injective_id, ?_,
    ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro x; simp
  · have h := linearSystemRank_exact_pair_sub (k := ℚ) (H := ℚ × ℚ) (H₁ := ℚ) (H₂ := ℚ) (V := ℚ)
      (Module.finrank_self ℚ) (φ := LinearMap.id) Function.injective_id
      (ev₁ := 0) (ev₂ := 0) (by intro x; simp)
    simp only [and_self, ↓reduceIte] at h
    exact h
  · rw [Module.finrank_prod, Module.finrank_self]; norm_num

/-- Active `[Nontrivial]` witness for the `+0` branch (`¬ (ev₁ = 0 ∧ ev₂ = 0)`) of
`linearSystemRank_exact_pair_sub` over `ℚ`: taking `H₁ = ℚ`, `H₂ = ℚ`, `H = ℚ`, `V = ℚ` with the
diagonal embedding `φ x = (x, x)` and `ev₁ = ev₂ = id` yields `r(H) = 0 = 0 + 0 + 0`. -/
theorem linearSystemRank_exact_pair_sub_witness_nonzero :
    Nontrivial ℚ ∧
      ∃ (φ : ℚ →ₗ[ℚ] (ℚ × ℚ)) (ev₁ ev₂ : ℚ →ₗ[ℚ] ℚ),
        Function.Injective φ ∧
        Function.Exact φ (ev₁.comp (LinearMap.fst ℚ ℚ ℚ) - ev₂.comp (LinearMap.snd ℚ ℚ ℚ)) ∧
        ¬ (ev₁ = 0 ∧ ev₂ = 0) ∧
        ((finrank ℚ ℚ : ℤ) - 1) =
          ((finrank ℚ ℚ : ℤ) - 1) + ((finrank ℚ ℚ : ℤ) - 1) + 0 ∧
        ((finrank ℚ ℚ : ℤ) - 1) = 0 := by
  classical
  let φ : ℚ →ₗ[ℚ] (ℚ × ℚ) := LinearMap.prod LinearMap.id LinearMap.id
  have hφ : Function.Injective φ := fun x y hxy ↦ congrArg Prod.fst hxy
  have hex : Function.Exact φ
      ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.fst ℚ ℚ ℚ) -
        (LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.snd ℚ ℚ ℚ)) := by
    intro ⟨x, y⟩
    change x - y = 0 ↔ (x, y) ∈ Set.range (fun t : ℚ ↦ (t, t))
    constructor
    · intro hxy; exact ⟨x, Prod.ext rfl (sub_eq_zero.mp hxy)⟩
    · rintro ⟨t, ht⟩
      have h1 : t = x := congrArg Prod.fst ht
      have h2 : t = y := congrArg Prod.snd ht
      rw [← h1, ← h2, sub_self]
  have hne : ¬ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 0 ∧ (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 0) := by
    rintro ⟨h0, _⟩
    exact one_ne_zero (LinearMap.congr_fun h0 (1 : ℚ))
  refine ⟨inferInstance, φ, LinearMap.id, LinearMap.id, hφ, hex, hne, ?_, ?_⟩
  · have h := linearSystemRank_exact_pair_sub (k := ℚ) (H := ℚ) (H₁ := ℚ) (H₂ := ℚ) (V := ℚ)
      (Module.finrank_self ℚ) hφ hex
    simp only [hne, ↓reduceIte] at h
    exact h
  · rw [Module.finrank_self]; norm_num

/-- Active `[Nontrivial]` witness for `LineBundleClass.retractionGlue` on `ℙ¹_ℚ`: gluing
`𝒪_{ℙ¹_ℚ}(1)` via `p₁ = 𝟙 ℙ¹_ℚ` with any class via a constant map through `Spec ℚ` recovers
`𝒪_{ℙ¹_ℚ}(1)` on pullback and preserves its Euler degree `1`. -/
theorem retractionGlue_projectiveLine_witness :
    Nontrivial (projectiveLine ℚ) ∧
      ∃ (L₁ : LineBundleClass (projectiveLine ℚ)) (p₂ : projectiveLine ℚ ⟶ projectiveLine ℚ),
        L₁ ≠ 1 ∧
        LineBundleClass.pullback (𝟙 (projectiveLine ℚ))
          (LineBundleClass.retractionGlue (𝟙 (projectiveLine ℚ)) p₂ L₁ L₁) = L₁ ∧
        LineBundleClass.intersectionNumber ℚ (𝟙 (projectiveLine ℚ) ≫ 𝟙 (projectiveLine ℚ))
          (LineBundleClass.retractionGlue (𝟙 (projectiveLine ℚ)) p₂ L₁ L₁) = 1 := by
  let L₁ : LineBundleClass (projectiveLine ℚ) :=
    ((projectiveLine.picardDegreeEquiv ℚ).symm 1).toMul
  have hdeg : LineBundleClass.eulerDegree ℚ L₁ = 1 := by
    have h := (projectiveLine.picardDegreeEquiv ℚ).apply_symm_apply 1
    rwa [projectiveLine.picardDegreeEquiv_apply] at h
  have hL₁_ne : L₁ ≠ 1 := by
    intro h1
    rw [h1, LineBundleClass.eulerDegree_one] at hdeg
    exact zero_ne_one hdeg
  let c : projectiveLine ℚ ⟶ Spec (.of ℚ) := projectiveLine ℚ ↘ Spec (.of ℚ)
  let q : Spec (.of ℚ) ⟶ projectiveLine ℚ := projectiveLine.infinitySection ℚ
  let p₂ : projectiveLine ℚ ⟶ projectiveLine ℚ := c ≫ q
  have hnt : Nontrivial (projectiveLine ℚ) :=
    ⟨⟨projectiveLine.polynomialChartι ℚ 0 (genericPoint (Spec (.of (Polynomial ℚ)))),
      q (closedPoint ℚ),
      fun h ↦ projectiveLine.infinitySection_notMem_range_polynomialChartι ℚ (closedPoint ℚ)
        (h ▸ ⟨_, rfl⟩)⟩⟩
  have hw : 𝟙 (projectiveLine ℚ) ≫ p₂ = c ≫ q := Category.id_comp _
  refine ⟨hnt, L₁, p₂, hL₁_ne,
    LineBundleClass.pullback_retractionGlue_left (𝟙 _) (𝟙 _) p₂ (Category.id_comp _) c q hw
      IsLocalRing.specializes_closedPoint L₁ L₁, ?_⟩
  rw [LineBundleClass.intersectionNumber_retractionGlue_left ℚ (𝟙 _) (𝟙 _) (𝟙 _) p₂
    (Category.id_comp _) c q hw IsLocalRing.specializes_closedPoint L₁ L₁,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id, hdeg]

end Witnesses

end TauCeti.AlgebraicGeometry

end
