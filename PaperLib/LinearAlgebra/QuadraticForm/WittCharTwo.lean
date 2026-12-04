module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic

/-!
# Characteristic-Two Witt Transitivity, Witt Cancellation, and Witt Extension

Over a field `K` of characteristic `2`, the polar bilinear form `Q.polarBilin` of a quadratic form
`Q : QuadraticForm K V` is alternating, so Mathlib and TauCeti's characteristic-`≠ 2` Witt
extension and Witt cancellation theorems (which assume `[NeZero (2 : K)]` or `[Invertible (2 : K)]`)
do not apply. We establish the characteristic-`2` counterparts for quadratic spaces `(V, Q)` whose
polar bilinear form `Q.polarBilin` is nondegenerate:

1. **Unconditional single-vector and symplectic-pair Witt transitivity** over any field `K` with
   `[CharP K 2]` (no finite-dimensionality or perfection hypothesis):
   `QuadraticForm.exists_orthogonalGroup_apply_eq_of_charTwo` and
   `QuadraticForm.exists_orthogonalGroup_apply_pair_eq_of_charTwo`.
2. **Characteristic-two Witt cancellation** over any field `K` with `[CharP K 2]`:
   `QuadraticForm.equivalent_of_equivalent_prod_of_charTwo` and
   `QuadraticForm.equivalent_of_equivalent_prod_right_of_charTwo`.
3. **Characteristic-two Witt extension** over any perfect field `K` with `[CharP K 2]` and
   `[PerfectField K]`: `QuadraticForm.exists_isometryEquiv_extend_of_charTwo`,
   `QuadraticForm.exists_orthogonalGroup_extend_of_charTwo`, and
   `QuadraticMap.IsometryEquiv.exists_extension_of_charTwo`.

## Main declarations

- `QuadraticForm.exists_symplectic_plane_splitting_of_charTwo`: orthogonal splitting of a
  symplectic plane `span {x₀, y₀}` with `Q.polarBilin x₀ y₀ = 1` in finite dimension.
- `QuadraticForm.exists_orthogonalGroup_apply_eq_of_charTwo`: `O(Q)` acts transitively on nonzero
  vectors of equal quadratic value when `Q.polarBilin.Nondegenerate`.
- `QuadraticForm.exists_orthogonalGroup_apply_pair_eq_of_charTwo`: `O(Q)` acts transitively on
  symplectic pairs `(x, y)` (`Q.polarBilin x y = 1`) with matching quadratic values.
- `QuadraticForm.equivalent_of_equivalent_prod_of_charTwo`,
  `QuadraticForm.equivalent_of_equivalent_prod_right_of_charTwo`: characteristic-`2` Witt
  cancellation for finite-dimensional polar-nondegenerate summands.
- `QuadraticForm.exists_isometryEquiv_extend_of_charTwo`,
  `QuadraticForm.exists_orthogonalGroup_extend_of_charTwo`,
  `QuadraticMap.IsometryEquiv.exists_extension_of_charTwo`: characteristic-`2` Witt extension over
  perfect fields.
-/

@[expose] public section

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

section CharTwoHelpers

private lemma add_self_vec_eq_zero (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] (v : V) : v + v = 0 := by
  rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]

private lemma sub_vec_eq_add (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] (u v : V) : u - v = u + v := by
  rw [sub_eq_add_neg, ← neg_one_smul K v, CharTwo.neg_eq, one_smul]

private lemma eq_of_add_eq_zero_vec (K : Type*) [Field K] [CharP K 2] {V : Type*}
    [AddCommGroup V] [Module K V] {u v : V} (h : u + v = 0) : u = v := by
  rw [← add_zero u, ← add_self_vec_eq_zero K v, ← add_assoc, h, zero_add]

private lemma polarBilin_symm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y : M) : Q.polarBilin x y = Q.polarBilin y x :=
  QuadraticMap.polar_comm Q x y

private lemma map_add_polarBilin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y : M) : Q (x + y) = Q x + Q y + Q.polarBilin x y :=
  QuadraticMap.map_add Q x y

private lemma polarBilin_prod {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    (Q₁.prod Q₂).polarBilin = LinearMap.BilinForm.prod Q₁.polarBilin Q₂.polarBilin :=
  LinearMap.BilinForm.ext fun x y ↦ by simp [QuadraticMap.polar]

private lemma polarBilin_prod_nondegenerate {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁}
    {Q₂ : QuadraticForm R M₂} (h₁ : Q₁.polarBilin.Nondegenerate)
    (h₂ : Q₂.polarBilin.Nondegenerate) : (Q₁.prod Q₂).polarBilin.Nondegenerate := by
  rw [polarBilin_prod]; exact LinearMap.BilinForm.nondegenerate_prod_iff.mpr ⟨h₁, h₂⟩

private lemma polarBilin_nondegenerate_of_isometryEquiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂} (e : Q₁.IsometryEquiv Q₂)
    (h₁ : Q₁.polarBilin.Nondegenerate) : Q₂.polarBilin.Nondegenerate := by
  refine ⟨fun x hx ↦ e.symm.map_eq_zero_iff.mp (h₁.1 (e.symm x) fun z ↦ ?_),
    fun y hy ↦ e.symm.map_eq_zero_iff.mp (h₁.2 (e.symm y) fun z ↦ ?_)⟩
  · have hp := e.polar_apply (e.symm x) z
    rw [e.apply_symm_apply] at hp
    exact hp.symm.trans (hx (e z))
  · have hp := e.polar_apply z (e.symm y)
    rw [e.apply_symm_apply] at hp
    exact hp.symm.trans (hy (e z))

private lemma restrict_polarBilin_nondegenerate_of_disjoint {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : Disjoint W (LinearMap.BilinForm.orthogonal Q.polarBilin W)) :
    (Q.restrict W).polarBilin.Nondegenerate := by
  rw [show (Q.restrict W).polarBilin = LinearMap.BilinForm.restrict Q.polarBilin W from
    LinearMap.BilinForm.ext fun _ _ ↦ rfl]
  exact LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal Q.polarBilin
    (isAlt_polarBilin Q).isRefl hW

private lemma restrict_orthogonal_polarBilin_nondegenerate {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {W : Submodule K V} (hW : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W)) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W)).polarBilin.Nondegenerate := by
  rw [show (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W)).polarBilin =
    LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.BilinForm.orthogonal Q.polarBilin W) from
      LinearMap.BilinForm.ext fun _ _ ↦ rfl]
  exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl
    (isAlt_polarBilin Q).isRefl hQ hW

/-- Over a finite-dimensional quadratic space `(V, Q)` in characteristic `2` with nondegenerate
polar form, any `[Nontrivial V]` admits a symplectic plane `span {x₀, y₀}` with
`Q.polarBilin x₀ y₀ = 1` and an orthogonal-complement splitting of codimension `2`. -/
theorem exists_symplectic_plane_splitting_of_charTwo {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) [Nontrivial V] :
    ∃ x₀ y₀ : V, Q.polarBilin x₀ y₀ = 1 ∧
      IsCompl (Submodule.span K {x₀, y₀})
        (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {x₀, y₀})) ∧
      (Q.restrict (Submodule.span K {x₀, y₀})).polarBilin.Nondegenerate ∧
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin
        (Submodule.span K {x₀, y₀}))).polarBilin.Nondegenerate ∧
      Module.finrank K ↥(LinearMap.BilinForm.orthogonal Q.polarBilin
        (Submodule.span K {x₀, y₀})) + 2 = Module.finrank K V := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : V, Q.polarBilin x₀ y₁ ≠ 0 := by
    by_contra h; push Not at h; exact hx₀ (hQ.1 x₀ h)
  let y₀ : V := (Q.polarBilin x₀ y₁)⁻¹ • y₁
  have hBxy : Q.polarBilin x₀ y₀ = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy₁]
  have hByx : Q.polarBilin y₀ x₀ = 1 := polarBilin_symm Q y₀ x₀ ▸ hBxy
  have hB := isAlt_polarBilin Q
  let P := Submodule.span K {x₀, y₀}
  have hcompl : IsCompl P (LinearMap.BilinForm.orthogonal Q.polarBilin P) := by
    refine (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hB.isRefl).mp <|
      (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (hB.isRefl.domRestrict P)).mpr
        fun z hz ↦ ?_
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp z.2
    have ha : a = 0 := by
      have hy : Q.polarBilin z y₀ = 0 := hz ⟨y₀, Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩⟩
      rw [← hab, map_add, LinearMap.add_apply, LinearMap.map_smul₂, LinearMap.map_smul₂,
        smul_eq_mul, smul_eq_mul, hBxy, hB y₀, mul_one, mul_zero, add_zero] at hy
      exact hy
    have hb : b = 0 := by
      have hx : Q.polarBilin z x₀ = 0 := hz ⟨x₀, Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩⟩
      rw [← hab, map_add, LinearMap.add_apply, LinearMap.map_smul₂, LinearMap.map_smul₂,
        smul_eq_mul, smul_eq_mul, hB x₀, hByx, mul_zero, mul_one, zero_add] at hx
      exact hx
    exact Subtype.ext (by simp [← hab, ha, hb])
  refine ⟨x₀, y₀, hBxy, hcompl, restrict_polarBilin_nondegenerate_of_disjoint hcompl.disjoint, ?_,
    LinearMap.BilinForm.IsAlt.finrank_orthogonal_span_pair_add_two hB hByx⟩
  rw [show (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin P)).polarBilin =
    LinearMap.BilinForm.restrict Q.polarBilin (LinearMap.BilinForm.orthogonal Q.polarBilin P) from
      LinearMap.BilinForm.ext fun _ _ ↦ rfl]
  exact LinearMap.BilinForm.IsAlt.restrict_nondegenerate_orthogonal_span_pair hB hByx hQ

private lemma exists_polarBilin_apply_eq_of_linearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} (hB : B.SeparatingLeft)
    {k : ℕ} {v : Fin k → V} (hv : LinearIndependent K v) (t : Fin k → K) :
    ∃ w : V, ∀ i, B (v i) w = t i := by
  let L : V →ₗ[K] (Fin k → K) :=
    { toFun := fun w i ↦ B (v i) w, map_add' := fun x y ↦ funext fun i ↦ map_add (B (v i)) x y
      map_smul' := fun r x ↦ funext fun i ↦ map_smul (B (v i)) r x }
  by_contra h
  have ht : t ∉ (LinearMap.range L).dualAnnihilator.dualCoannihilator := by
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact fun ⟨w, hw⟩ ↦ h ⟨w, fun i ↦ congrFun hw i⟩
  rw [Submodule.mem_dualCoannihilator] at ht; push Not at ht; obtain ⟨φ, hφ_ann, hφ_t⟩ := ht
  let c : Fin k → K := fun i ↦ φ (Pi.single i 1)
  have hc0 : c ≠ 0 := fun hc ↦ hφ_t <| by
    have hφ_eq : φ = 0 := LinearMap.ext fun f ↦ by
      rw [← Finset.univ_sum_single f, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show Pi.single i (f i) = f i • Pi.single i (1 : K) by ext j; simp [Pi.single_apply],
        map_smul, show φ (Pi.single i 1) = 0 from congrFun hc i, smul_zero]
    simp [hφ_eq]
  have hBsum : ∑ i, c i • v i = 0 := hB _ fun w ↦ by
    have hLw := (Submodule.mem_dualAnnihilator _).mp hφ_ann (L w) ⟨w, rfl⟩
    have hLw' : φ (∑ i, B (v i) w • Pi.single i 1) = 0 := by
      convert hLw using 2; ext j; simp [L, Finset.sum_apply, Pi.single_apply]
    simp only [map_sum, map_smul, smul_eq_mul] at hLw'; simpa [c, mul_comm] using hLw'
  exact hc0 (funext fun i ↦ linearIndependent_iff'.mp hv Finset.univ c hBsum i (Finset.mem_univ i))

private lemma reflection_transports_charTwo {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {x y : V}
    (hQeq : Q x = Q y) [Invertible (Q (x + y))] : reflection Q (x + y) x = y := by
  have hB : polar Q (x + y) x = Q (x + y) := by
    have hadd := map_add_polarBilin Q x y
    rw [hQeq, CharTwo.add_self_eq_zero, zero_add] at hadd
    change Q.polarBilin (x + y) x = Q (x + y)
    rw [map_add, LinearMap.add_apply, isAlt_polarBilin Q x, zero_add, polarBilin_symm, hadd]
  rw [reflection_apply, sub_vec_eq_add K, hB, invOf_mul_self, one_smul,
    ← add_assoc, add_self_vec_eq_zero K, zero_add]

private lemma linearIndependent_pair_of_ne_smul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {a b : V} (ha : a ≠ 0) (hb : ∀ c : K, b ≠ c • a) :
    LinearIndependent K ![a, b] := by
  rw [LinearIndependent.pair_iff]; intro s t hst
  by_cases ht : t = 0
  · subst ht; simp only [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right ha, rfl⟩
  · exfalso; apply hb (-t⁻¹ * s); rw [neg_mul, neg_smul, ← add_eq_zero_iff_eq_neg]
    have h1 := congrArg (t⁻¹ • ·) hst
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero, add_comm] at h1
    exact h1

end CharTwoHelpers

section CharTwoTransitivityAndCancellation

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

private lemma exists_isotropic_partner_charTwo {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {x : V} (hx : x ≠ 0) (hQx : Q x = 0) :
    ∃ v : V, Q v = 0 ∧ polar Q x v = 1 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, Q.polarBilin x v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (hQ.1 x h)
  obtain ⟨v₁, hxv₁⟩ : ∃ v₁ : V, Q.polarBilin x v₁ = 1 :=
    ⟨(Q.polarBilin x v₀)⁻¹ • v₀, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]⟩
  refine ⟨v₁ + Q v₁ • x, ?_, ?_⟩
  · rw [map_add_polarBilin Q v₁ (Q v₁ • x), QuadraticMap.map_smul, hQx, smul_eq_mul, mul_zero,
      add_zero, map_smul, smul_eq_mul, polarBilin_symm, hxv₁, mul_one, CharTwo.add_self_eq_zero]
  · change Q.polarBilin x (v₁ + Q v₁ • x) = 1
    rw [map_add, map_smul, smul_eq_mul, isAlt_polarBilin Q x, mul_zero, add_zero]; exact hxv₁

/-- **Single-vector Witt transitivity in characteristic `2`**: over any field `K` of
characteristic `2` (without finite-dimensionality or perfection), `O(Q)` acts transitively on
nonzero vectors of a fixed quadratic value whenever `Q.polarBilin` is nondegenerate. -/
theorem exists_orthogonalGroup_apply_eq_of_charTwo {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : Q x = Q y) :
    ∃ g : orthogonalGroup Q, (g : V ≃ₗ[K] V) x = y := by
  by_cases heq : x = y
  · exact ⟨1, by simp [heq]⟩
  by_cases hBxy : Q.polarBilin x y ≠ 0
  · let _ : Invertible (Q (x + y)) := invertibleOfNonzero (by
      rw [map_add_polarBilin, hxy, CharTwo.add_self_eq_zero, zero_add]; exact hBxy)
    exact ⟨reflectionOrthogonal Q (x + y), by simpa using reflection_transports_charTwo hxy⟩
  push Not at hBxy
  by_cases hQx : Q x ≠ 0
  · let z : V := x + y
    have hQz : Q z = 0 := by rw [map_add_polarBilin, hxy, hBxy, CharTwo.add_self_eq_zero, zero_add]
    have hli : LinearIndependent K ![z, x] := linearIndependent_pair_of_ne_smul
      (fun h ↦ heq (eq_of_add_eq_zero_vec K h))
      (fun c hc ↦ hQx (by rw [hc, QuadraticMap.map_smul, hQz, smul_eq_mul, mul_zero]))
    obtain ⟨w, hw⟩ := exists_polarBilin_apply_eq_of_linearIndependent hQ.1 hli ![0, 1]
    have hzw : polar Q z w = 0 := by simpa using hw 0
    have hxw : polar Q x w = 1 := by simpa using hw 1
    have hxz : polar Q x z = 0 := by
      change Q.polarBilin x z = 0; rw [map_add, isAlt_polarBilin Q x, hBxy, zero_add]
    refine ⟨⟨transvection Q hQz hzw, transvection_mem_orthogonalGroup hQz hzw⟩, ?_⟩
    change transvection Q hQz hzw x = y
    rw [transvection_apply, hxz, hxw, zero_smul, mul_zero, zero_smul, add_zero, sub_zero,
      one_smul, sub_vec_eq_add K, show x + z = y by simp [z, ← add_assoc, add_self_vec_eq_zero K]]
  · push Not at hQx; have hQy : Q y = 0 := hxy.symm.trans hQx
    by_cases hdep : ∃ c : K, y = c • x
    · obtain ⟨c, rfl⟩ := hdep
      obtain ⟨v, hvQ, hxv⟩ := exists_isotropic_partner_charTwo hQ hx hQx
      let u_c : Kˣ := Units.mk0 c fun h ↦ hy (by simp [h])
      exact ⟨hyperbolicPairTorus Q hQx hvQ hxv u_c, hyperbolicPairTorus_apply_left hQx hvQ hxv u_c⟩
    · push Not at hdep
      obtain ⟨v₀, hv₀⟩ := exists_polarBilin_apply_eq_of_linearIndependent hQ.1
        (linearIndependent_pair_of_ne_smul hx (hdep ·)) ![1, 1]
      have hxv₀ : Q.polarBilin x v₀ = 1 := by simpa using hv₀ 0
      have hyv₀ : Q.polarBilin y v₀ = 1 := by simpa using hv₀ 1
      let v : V := v₀ + Q v₀ • x
      have hvQ : Q v = 0 := by
        rw [map_add_polarBilin, QuadraticMap.map_smul, hQx, smul_eq_mul, mul_zero, add_zero,
          map_smul, smul_eq_mul, polarBilin_symm, hxv₀, mul_one, CharTwo.add_self_eq_zero]
      have hxv : Q.polarBilin x v = 1 := by
        rw [map_add, map_smul, smul_eq_mul, hxv₀, isAlt_polarBilin Q x, mul_zero, add_zero]
      have hyv : Q.polarBilin y v = 1 := by
        rw [map_add, map_smul, smul_eq_mul, hyv₀, polarBilin_symm Q y x, hBxy, mul_zero, add_zero]
      have hQxv : Q (x + v) = 1 := by rw [map_add_polarBilin, hQx, hvQ, hxv]; simp
      have hQvy : Q (v + y) = 1 := by rw [map_add_polarBilin, hvQ, hQy, polarBilin_symm, hyv]; simp
      let _ : Invertible (Q (x + v)) := invertibleOne.copy _ hQxv
      let _ : Invertible (Q (v + y)) := invertibleOne.copy _ hQvy
      refine ⟨reflectionOrthogonal Q (v + y) * reflectionOrthogonal Q (x + v), ?_⟩
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal]
      rw [reflection_transports_charTwo (hQx.trans hvQ.symm),
        reflection_transports_charTwo (hvQ.trans hQy.symm)]

/-- **Symplectic-pair Witt transitivity in characteristic `2`**: over any field `K` of
characteristic `2` (without finite-dimensionality or perfection), any two pairs `(x', y')` and
`(x, y)` sharing quadratic values and having `Q.polarBilin x y = 1 = Q.polarBilin x' y'` are
related by an element of `O(Q)`, provided `Q.polarBilin` is nondegenerate. -/
theorem exists_orthogonalGroup_apply_pair_eq_of_charTwo {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {x y x' y' : V} (hx : Q x' = Q x) (hy : Q y' = Q y)
    (hB : Q.polarBilin x y = 1) (hB' : Q.polarBilin x' y' = 1) :
    ∃ g : orthogonalGroup Q, (g : V ≃ₗ[K] V) x' = x ∧ (g : V ≃ₗ[K] V) y' = y := by
  obtain ⟨g₁, hg₁⟩ := exists_orthogonalGroup_apply_eq_of_charTwo hQ
    (fun h ↦ by simp [h] at hB') (fun h ↦ by simp [h] at hB) hx
  let y'' : V := (g₁ : V ≃ₗ[K] V) y'
  have hy''Q : Q y'' = Q y := (map_app_of_mem_orthogonalGroup g₁.2 y').trans hy
  have hBxy'' : Q.polarBilin x y'' = 1 := by
    rw [← hg₁, polarBilin_apply_apply, polar_apply_of_mem_orthogonalGroup g₁.2]; exact hB'
  let z : V := y'' + y
  by_cases hz0 : z = 0
  · exact ⟨g₁, hg₁, eq_of_add_eq_zero_vec K hz0⟩
  have hBxz : Q.polarBilin x z = 0 := by rw [map_add, hBxy'', hB, CharTwo.add_self_eq_zero]
  by_cases hQz : Q z ≠ 0
  · let _ : Invertible (Q z) := invertibleOfNonzero hQz
    refine ⟨reflectionOrthogonal Q z * g₁, ?_, ?_⟩
    · simp only [Subgroup.coe_mul, mul_apply_eq_comp, coe_reflectionOrthogonal, hg₁]
      exact reflection_apply_of_polar_eq_zero Q z
        (by rw [← polarBilin_apply_apply, polarBilin_symm]; exact hBxz)
    · simpa [mul_apply_eq_comp, z] using reflection_transports_charTwo hy''Q
  push Not at hQz
  have hBy''y : Q.polarBilin y'' y = 0 := by
    have hadd := map_add_polarBilin Q y'' y
    rw [hy''Q, CharTwo.add_self_eq_zero, zero_add, show Q (y'' + y) = 0 from hQz] at hadd
    exact hadd.symm
  have hBy''z : Q.polarBilin y'' z = 0 := by rw [map_add, isAlt_polarBilin Q y'', hBy''y, zero_add]
  have hli : LinearIndependent K ![z, x, y''] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hb2 : c 2 = 0 := by
      have h1 := congrArg (Q.polarBilin · x) hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        polarBilin_symm Q z x, hBxz, isAlt_polarBilin Q x, polarBilin_symm Q y'' x, hBxy'',
        mul_zero, mul_one, zero_add, map_zero] at h1
      exact h1
    have hb1 : c 1 = 0 := by
      have h1 := congrArg (Q.polarBilin · y'') hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        polarBilin_symm Q z y'', hBy''z, hBxy'', isAlt_polarBilin Q y'', mul_zero, mul_one,
        zero_add, add_zero, map_zero] at h1
      exact h1
    have hb0 : c 0 = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hb1, hb2, zero_smul, add_zero, smul_eq_zero] at hc; exact hc.resolve_right hz0
    intro i; fin_cases i <;> assumption
  obtain ⟨w, hw⟩ := exists_polarBilin_apply_eq_of_linearIndependent hQ.1 hli ![0, 0, 1]
  have hzw : polar Q z w = 0 := by simpa using hw 0
  have hxw : polar Q x w = 0 := by simpa using hw 1
  have hy''w : polar Q y'' w = 1 := by simpa using hw 2
  refine ⟨⟨transvection Q hQz hzw, transvection_mem_orthogonalGroup hQz hzw⟩ * g₁, ?_, ?_⟩
  · simp only [Subgroup.coe_mul, mul_apply_eq_comp, hg₁]
    exact transvection_apply_of_polar_eq_zero hQz hzw hBxz hxw
  · change transvection Q hQz hzw y'' = y
    rw [transvection_apply, show polar Q y'' z = 0 from hBy''z, hy''w,
      zero_smul, mul_zero, zero_smul, add_zero, sub_zero, one_smul, sub_vec_eq_add K,
      show y'' + z = y by simp [z, ← add_assoc, add_self_vec_eq_zero K]]

private def prodCancelIsometryEquivCharTwo {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₀ : Q₀.polarBilin.Nondegenerate) (e : (Q₀.prod Q₁).IsometryEquiv (Q₀.prod Q₂))
    (he : ∀ u : V₀, e (u, 0) = (u, 0)) : Q₁.IsometryEquiv Q₂ := by
  have polar_prod_right₁ (p : V₀ × V₁) (u : V₀) : polar (Q₀.prod Q₁) p (u, 0) = polar Q₀ p.1 u := by
    simp only [QuadraticMap.polar, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add, add_zero,
      map_zero]; abel
  have polar_prod_right₂ (p : V₀ × V₂) (u : V₀) : polar (Q₀.prod Q₂) p (u, 0) = polar Q₀ p.1 u := by
    simp only [QuadraticMap.polar, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add, add_zero,
      map_zero]; abel
  have he_fst (v : V₁) : (e (0, v)).1 = 0 := hQ₀.1 _ fun u ↦ by
    have hp := e.polar_apply (0, v) (u, 0)
    rw [he, polar_prod_right₂, polar_prod_right₁] at hp
    simpa [QuadraticMap.polar] using hp
  have hes_fst (w : V₂) : (e.symm (0, w)).1 = 0 := hQ₀.1 _ fun u ↦ by
    have hp := e.symm.polar_apply (0, w) (u, 0)
    have hsu : e.symm (u, 0) = (u, 0) := by rw [← he u, e.symm_apply_apply]
    rw [hsu, polar_prod_right₁, polar_prod_right₂] at hp
    simpa [QuadraticMap.polar] using hp
  let f := LinearMap.snd K V₀ V₂ ∘ₗ (e : (V₀ × V₁) ≃ₗ[K] V₀ × V₂).toLinearMap ∘ₗ
    LinearMap.inr K V₀ V₁
  let g := LinearMap.snd K V₀ V₁ ∘ₗ (e.symm : (V₀ × V₂) ≃ₗ[K] V₀ × V₁).toLinearMap ∘ₗ
    LinearMap.inr K V₀ V₂
  refine
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap f g (LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun v ↦ ?_)
      map_app' := fun v ↦ ?_ }
  · have h : ((0 : V₀), (e.symm (0, w)).2) = e.symm (0, w) := Prod.ext (hes_fst w).symm rfl
    change (e (0, (e.symm (0, w)).2)).2 = w; rw [h, e.apply_symm_apply]
  · have h : ((0 : V₀), (e (0, v)).2) = e (0, v) := Prod.ext (he_fst v).symm rfl
    change (e.symm (0, (e (0, v)).2)).2 = v; rw [h, e.symm_apply_apply]
  · have h := e.map_app (0, v)
    rw [QuadraticMap.prod_apply, QuadraticMap.prod_apply, he_fst v] at h; simpa [f] using h

private lemma equivalent_of_equivalent_prod_charTwo_aux (n : ℕ) :
    ∀ {V₀ : Type*} [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
      {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
      {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂},
      Module.finrank K V₀ = n → Q₀.polarBilin.Nondegenerate → Q₁.polarBilin.Nondegenerate →
        (Q₀.prod Q₁).Equivalent (Q₀.prod Q₂) → Q₁.Equivalent Q₂ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₀ _ _ _ V₁ V₂ _ _ _ _ Q₀ Q₁ Q₂ hn hQ₀ hQ₁ ⟨e⟩
    by_cases hn0 : n = 0
    · have : Subsingleton V₀ := Module.finrank_zero_iff.mp (hn.trans hn0)
      have : Unique V₀ := uniqueOfSubsingleton 0
      exact ⟨(IsometryEquiv.uniqueProd Q₀ Q₁).symm.trans (e.trans (IsometryEquiv.uniqueProd Q₀ Q₂))⟩
    have : Nontrivial V₀ := Module.nontrivial_of_finrank_pos (hn ▸ Nat.pos_of_ne_zero hn0)
    obtain ⟨x₀, y₀, hBxy, hPU_compl, hP_nd, hU_nd, hU_dim⟩ :=
      exists_symplectic_plane_splitting_of_charTwo hQ₀
    let P := Submodule.span K {x₀, y₀}; let U := LinearMap.BilinForm.orthogonal Q₀.polarBilin P
    have hpolar_inl (x y : V₀) : polar (Q₀.prod Q₁) (x, 0) (y, 0) = Q₀.polarBilin x y := by
      simp [QuadraticMap.polar]
    obtain ⟨g, hgx, hgy⟩ := exists_orthogonalGroup_apply_pair_eq_of_charTwo
      (polarBilin_nondegenerate_of_isometryEquiv e (polarBilin_prod_nondegenerate hQ₀ hQ₁))
      (x := (x₀, 0)) (y := (y₀, 0)) (x' := e (x₀, 0)) (y' := e (y₀, 0))
      (by simp) (by simp) (by simp [hBxy])
      (by
        change polar (Q₀.prod Q₂) (e (x₀, 0)) (e (y₀, 0)) = 1
        rw [e.polar_apply, hpolar_inl, hBxy])
    let e' := e.trans (orthogonalGroupEquivIsometryEquiv (Q₀.prod Q₂) g)
    have he'_P : ∀ p : P, e' (p.1, 0) = (p.1, 0) := fun ⟨p, hp⟩ ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
      have h1 : (a • x₀ + b • y₀, (0 : V₁)) = a • (x₀, (0 : V₁)) + b • (y₀, (0 : V₁)) := by
        ext <;> simp
      have h2 : (a • x₀ + b • y₀, (0 : V₂)) = a • (x₀, (0 : V₂)) + b • (y₀, (0 : V₂)) := by
        ext <;> simp
      rw [h1, map_add, map_smul, map_smul, h2]
      simp [e', hgx, hgy]
    let d := IsometryEquiv.prodRestrictOrthogonal Q₀ P hPU_compl
    let E₁ := IsometryEquiv.prodAssoc (Q₀.restrict P) (Q₀.restrict U) Q₁
    let E₂ := IsometryEquiv.prodAssoc (Q₀.restrict P) (Q₀.restrict U) Q₂
    let e'' := E₁.symm.trans ((d.prod (IsometryEquiv.refl Q₁)).trans
      (e'.trans ((d.symm.prod (IsometryEquiv.refl Q₂)).trans E₂)))
    have he''_fix : ∀ p : P, e'' (p, 0) = (p, 0) := fun p ↦ by
      have hd1 : d (p, 0) = p.1 := by simp [d]
      have hd2 : d.symm p.1 = (p, 0) := d.symm_apply_eq.mpr hd1.symm
      have hE1 : E₁.symm (p, (0 : ↥U × V₁)) = ((p, 0), 0) :=
        E₁.symm_apply_eq.mpr (by rw [IsometryEquiv.prodAssoc_apply]; rfl)
      have h2 : (d.prod (IsometryEquiv.refl Q₁)) ((p, 0), 0) = (p.1, 0) := Prod.ext hd1 rfl
      have h3 : (d.symm.prod (IsometryEquiv.refl Q₂)) (p.1, 0) = ((p, 0), 0) := Prod.ext hd2 rfl
      change E₂ ((d.symm.prod (IsometryEquiv.refl Q₂))
        (e' ((d.prod (IsometryEquiv.refl Q₁)) (E₁.symm (p, 0))))) = (p, 0)
      rw [hE1, h2, he'_P p, h3, IsometryEquiv.prodAssoc_apply]; rfl
    have hlt : Module.finrank K ↥U < n := by
      have hsum : Module.finrank K ↥U + 2 = n := hU_dim.trans hn
      omega
    exact ih (Module.finrank K ↥U) hlt rfl hU_nd hQ₁
      ⟨prodCancelIsometryEquivCharTwo hP_nd e'' he''_fix⟩

/-- **Characteristic-two Witt cancellation**: over any field `K` of characteristic `2`, a
finite-dimensional summand `Q₀` with nondegenerate polar form cancels on the left from an
orthogonal sum with a polar-nondegenerate form `Q₁`. -/
theorem equivalent_of_equivalent_prod_of_charTwo {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    [FiniteDimensional K V₀] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂} (hQ₀ : Q₀.polarBilin.Nondegenerate)
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (h : (Q₀.prod Q₁).Equivalent (Q₀.prod Q₂)) :
    Q₁.Equivalent Q₂ :=
  equivalent_of_equivalent_prod_charTwo_aux (Module.finrank K V₀) rfl hQ₀ hQ₁ h

/-- **Characteristic-two Witt cancellation (right summand)**. -/
theorem equivalent_of_equivalent_prod_right_of_charTwo {V₀ : Type*} [AddCommGroup V₀] [Module K V₀]
    [FiniteDimensional K V₀] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₀ : QuadraticForm K V₀} {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂} (hQ₀ : Q₀.polarBilin.Nondegenerate)
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (h : (Q₁.prod Q₀).Equivalent (Q₂.prod Q₀)) :
    Q₁.Equivalent Q₂ :=
  equivalent_of_equivalent_prod_of_charTwo hQ₀ hQ₁
    (Equivalent.trans ⟨IsometryEquiv.prodComm Q₀ Q₁⟩ (h.trans ⟨IsometryEquiv.prodComm Q₂ Q₀⟩))

end CharTwoTransitivityAndCancellation

section CharTwoWittExtension

private lemma eq_zero_of_add_smul_eq_zero_of_not_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {S : Submodule K V} {v x : V} {c : K}
    (hv : v ∉ S) (hx : x ∈ S) (h : x + c • v = 0) : x = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hc; apply hv
    have h1 := congrArg (c⁻¹ • ·) h
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero, add_eq_zero_iff_eq_neg] at h1
    exact neg_neg v ▸ S.neg_mem (h1 ▸ S.smul_mem c⁻¹ hx)
  exact ⟨by simpa [hc] using h, hc⟩

private lemma exists_span_singleton_extend_linearMap {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {S : Submodule K V} (f : S →ₗ[K] V)
    (hf_inj : Function.Injective f) {v v' : V} (hv : v ∉ S) (hv' : v' ∉ LinearMap.range f) :
    ∃ F : ↥(S ⊔ (K ∙ v)) →ₗ[K] V, Function.Injective F ∧
      (∀ x : S, F ⟨x.1, Submodule.mem_sup_left x.2⟩ = f x) ∧
      (∀ x : ↥(S ⊔ (K ∙ v)), ∃ (s : S) (c : K), x.1 = s.1 + c • v ∧ F x = f s + c • v') := by
  let S₁ : Submodule K V := S ⊔ (K ∙ v)
  let φ : (S × K) →ₗ[K] S₁ :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2 • v, Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
        (Submodule.mem_sup_right (Submodule.smul_mem _ p.2 (Submodule.mem_span_singleton_self v)))⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add, smul_smul]) }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hdiff : (p.1.1 - q.1.1) + (p.2 - q.2) • v = 0 := by
        have h0 := sub_eq_zero.mpr (congrArg Subtype.val hpq)
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rw [sub_smul]; abel_nf at h0 ⊢; exact h0
      obtain ⟨h1, h2⟩ := eq_zero_of_add_smul_eq_zero_of_not_mem hv (S.sub_mem p.1.2 q.1.2) hdiff
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (sub_eq_zero.mp h2)
    · obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; exact ⟨(⟨s, hs⟩, c), rfl⟩
  let eqv₁ : (S × K) ≃ₗ[K] S₁ := LinearEquiv.ofBijective φ hφ_bij
  let F_prod : (S × K) →ₗ[K] V :=
    { toFun := fun p ↦ f p.1 + p.2 • v', map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun r p ↦ by simp [smul_add, smul_smul] }
  let F : S₁ →ₗ[K] V := F_prod ∘ₗ eqv₁.symm.toLinearMap
  refine ⟨F, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hFp_inj : Function.Injective F_prod := fun p q hpq ↦ by
      have hdiff : (f p.1 - f q.1) + (p.2 - q.2) • v' = 0 := by
        have h0 := sub_eq_zero.mpr hpq; simp only [F_prod, LinearMap.coe_mk, AddHom.coe_mk] at h0
        rw [sub_smul]; abel_nf at h0 ⊢; exact h0
      obtain ⟨h1, h2⟩ := eq_zero_of_add_smul_eq_zero_of_not_mem hv'
        ((LinearMap.range f).sub_mem ⟨p.1, rfl⟩ ⟨q.1, rfl⟩) hdiff
      exact Prod.ext (hf_inj (sub_eq_zero.mp h1)) (sub_eq_zero.mp h2)
    exact hFp_inj.comp eqv₁.symm.injective
  · rw [show (⟨x.1, Submodule.mem_sup_left x.2⟩ : S₁) = eqv₁ (x, 0) from
      Subtype.ext (by simp [eqv₁, φ])]
    simp [F, F_prod]
  · obtain ⟨⟨s, c⟩, rfl⟩ := eqv₁.surjective x; exact ⟨s, c, rfl, by simp [F, F_prod]⟩

private lemma exists_nonzero_isotropic_in_rad_of_two_le_finrank {K V : Type*} [Field K]
    [CharP K 2] [PerfectField K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (R : Submodule K V) (hR_iso : ∀ x ∈ R, ∀ y ∈ R, Q.polarBilin x y = 0)
    (hdim : 2 ≤ Module.finrank K R) : ∃ u ∈ R, u ≠ 0 ∧ Q u = 0 := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  obtain ⟨v₁, hv₁R, hv₁0, v₂, hv₂R, hv₂_not⟩ :
      ∃ v₁ ∈ R, v₁ ≠ 0 ∧ ∃ v₂ ∈ R, v₂ ∉ K ∙ v₁ := by
    have hRne : R ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
    obtain ⟨v₁, hv₁R, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRne
    refine ⟨v₁, hv₁R, hv₁0, ?_⟩; by_contra h; push Not at h
    have hmono := Submodule.finrank_mono (h : R ≤ K ∙ v₁)
    rw [finrank_span_singleton hv₁0] at hmono; omega
  by_cases hQv₁ : Q v₁ = 0
  · exact ⟨v₁, hv₁R, hv₁0, hQv₁⟩
  let _ : PerfectRing K 2 := PerfectField.toPerfectRing 2
  let c : K := (frobeniusEquiv K 2).symm (Q v₂ / Q v₁)
  have hc_sq : c ^ 2 = Q v₂ / Q v₁ := (frobeniusEquiv K 2).apply_symm_apply (Q v₂ / Q v₁)
  refine ⟨v₂ + c • v₁, R.add_mem hv₂R (R.smul_mem c hv₁R),
    fun h0 ↦ hv₂_not (Submodule.mem_span_singleton.mpr ⟨c, (eq_of_add_eq_zero_vec K h0).symm⟩), ?_⟩
  rw [map_add_polarBilin, QuadraticMap.map_smul, smul_eq_mul, ← pow_two, hc_sq,
    div_mul_cancel₀ _ hQv₁, CharTwo.add_self_eq_zero, zero_add, map_smul,
    hR_iso v₂ hv₂R v₁ hv₁R, smul_zero]

private lemma exists_hyperbolic_partner_for_rad_vec {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {S₀ : Submodule K V} {u : V} (huQ : Q u = 0)
    (hu_not : u ∉ S₀) (hu_orth : u ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S₀) :
    ∃ v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S₀, Q v = 0 ∧ Q.polarBilin u v = 1 := by
  have hB_alt := isAlt_polarBilin Q
  have hex : ∃ v₀ ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S₀, Q.polarBilin u v₀ ≠ 0 := by
    by_contra h; push Not at h; apply hu_not
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hQ hB_alt.isRefl S₀]
    exact fun v hv ↦ polarBilin_symm Q v u ▸ h v hv
  obtain ⟨v₀, hv₀_orth, hv₀⟩ := hex
  obtain ⟨v₁, hv₁_orth, huv₁⟩ :
      ∃ v₁ ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S₀, Q.polarBilin u v₁ = 1 :=
    ⟨(Q.polarBilin u v₀)⁻¹ • v₀, Submodule.smul_mem _ _ hv₀_orth,
      by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]⟩
  refine ⟨v₁ + Q v₁ • u, Submodule.add_mem _ hv₁_orth (Submodule.smul_mem _ _ hu_orth), ?_, ?_⟩
  · rw [map_add_polarBilin Q v₁ (Q v₁ • u), QuadraticMap.map_smul, huQ, smul_eq_mul, mul_zero,
      add_zero, map_smul, smul_eq_mul, polarBilin_symm, huv₁, mul_one, CharTwo.add_self_eq_zero]
  · rw [map_add, map_smul, smul_eq_mul, hB_alt u, mul_zero, add_zero]; exact huv₁

private lemma witt_extension_charTwo_base {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate)
    {S : Submodule K V} (hR : S ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S = ⊥)
    (f : S →ₗ[K] V) (hf_inj : Function.Injective f) (hf_Q : ∀ x : S, Q (f x) = Q x) :
    ∃ Φ : Q.IsometryEquiv Q, ∀ x : S, Φ (x : V) = f x := by
  have hB_alt := isAlt_polarBilin Q; let S' := LinearMap.range f
  let f_iso : (Q.restrict S).IsometryEquiv (Q.restrict S') :=
    { toLinearEquiv := LinearEquiv.ofInjective f hf_inj, map_app' := fun x ↦ hf_Q x }
  have hS_disj : Disjoint S (LinearMap.BilinForm.orthogonal Q.polarBilin S) := disjoint_iff.mpr hR
  have hS_compl : IsCompl S (LinearMap.BilinForm.orthogonal Q.polarBilin S) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB_alt.isRefl).mpr hS_disj
  have hS_nd := restrict_polarBilin_nondegenerate_of_disjoint hS_disj
  have hS'_compl : IsCompl S' (LinearMap.BilinForm.orthogonal Q.polarBilin S') :=
    (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hB_alt.isRefl).mp
      (by rw [← show (Q.restrict S').polarBilin = LinearMap.BilinForm.restrict Q.polarBilin S' from
            LinearMap.BilinForm.ext fun _ _ ↦ rfl]
          exact polarBilin_nondegenerate_of_isometryEquiv f_iso hS_nd)
  let d := IsometryEquiv.prodRestrictOrthogonal Q S hS_compl
  let d' := IsometryEquiv.prodRestrictOrthogonal Q S' hS'_compl
  obtain ⟨g⟩ := equivalent_of_equivalent_prod_of_charTwo hS_nd
    (restrict_orthogonal_polarBilin_nondegenerate hQ hS_compl)
    ⟨d.trans (d'.symm.trans (f_iso.symm.prod (IsometryEquiv.refl _)))⟩
  refine ⟨d.symm.trans ((f_iso.prod g).trans d'), fun x ↦ ?_⟩
  have hd : d.symm (x : V) = (x, 0) := d.symm_apply_eq.mpr (by simp [d])
  rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, hd,
    show (f_iso.prod g) (x, 0) = (f_iso x, 0) from Prod.ext rfl (map_zero g)]
  change IsometryEquiv.prodRestrictOrthogonal Q S' hS'_compl (f_iso x, 0) = (f x : V)
  rw [IsometryEquiv.prodRestrictOrthogonal_apply, Submodule.coe_zero, add_zero]
  exact LinearEquiv.ofInjective_apply (f := f) (h := hf_inj) x

variable {K V : Type*} [Field K] [CharP K 2] [PerfectField K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma witt_extension_charTwo_aux {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (r : ℕ) :
    ∀ (S : Submodule K V) (f : S →ₗ[K] V),
      Module.finrank K ↥(S ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S) = r →
      Function.Injective f → (∀ x : S, Q (f x) = Q x) →
      ∃ Φ : Q.IsometryEquiv Q, ∀ x : S, Φ (x : V) = f x := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro S f hr hf_inj hf_Q
    let R := S ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S
    have hf_B (x y : S) : Q.polarBilin (f x) (f y) = Q.polarBilin x y := by
      have h1 := hf_Q (x + y)
      rw [map_add, Submodule.coe_add, map_add_polarBilin, map_add_polarBilin,
        hf_Q x, hf_Q y] at h1
      exact add_left_cancel h1
    by_cases hr0 : r = 0
    · exact witt_extension_charTwo_base hQ (Submodule.eq_bot_iff _ |>.mpr fun x hx ↦
        congrArg Subtype.val ((Module.finrank_zero_iff.mp (hr.trans hr0)).elim ⟨x, hx⟩ 0))
        f hf_inj hf_Q
    by_cases h_iso : ∃ u ∈ R, u ≠ 0 ∧ Q u = 0
    · obtain ⟨u, huR, hu0, huQ⟩ := h_iso; have huS : u ∈ S := huR.1
      let u_S : ↥S := ⟨u, huS⟩
      let L : Submodule K ↥S := K ∙ u_S
      obtain ⟨T₀, hT₀⟩ := Submodule.exists_isCompl L
      have hLT_bot (t : ↥S) (htL : t ∈ L) (htT : t ∈ T₀) : t = 0 := by
        have hmem : t ∈ L ⊓ T₀ := ⟨htL, htT⟩
        rwa [hT₀.inf_eq_bot, Submodule.mem_bot] at hmem
      have hu_not_S₀ : u ∉ T₀.map S.subtype := fun ⟨t, ht, htu⟩ ↦ hu0 <| by
        have htu' : u_S = t := Subtype.ext htu.symm
        exact congrArg Subtype.val (hLT_bot u_S (Submodule.mem_span_singleton_self u_S) (htu' ▸ ht))
      obtain ⟨v, hv_orth, hvQ, huv⟩ := exists_hyperbolic_partner_for_rad_vec hQ huQ hu_not_S₀
        (LinearMap.BilinForm.orthogonal_le (Submodule.map_subtype_le S T₀) huR.2)
      let u' : V := f u_S; have hu'Q : Q u' = 0 := (hf_Q u_S).trans huQ
      have hu'_orth : u' ∈ LinearMap.BilinForm.orthogonal Q.polarBilin (LinearMap.range f) := by
        rintro _ ⟨y, rfl⟩
        rw [show Q.polarBilin (f y) u' = Q.polarBilin y u_S from hf_B y u_S]
        exact polarBilin_symm Q y u ▸ huR.2 y y.2
      have hu'_not_S₀' : u' ∉ T₀.map f := fun ⟨t, ht, htu⟩ ↦ hu0 <| by
        have htu' : u_S = t := hf_inj htu.symm
        exact congrArg Subtype.val (hLT_bot u_S (Submodule.mem_span_singleton_self u_S) (htu' ▸ ht))
      obtain ⟨v', hv'_orth, hv'Q, huv'⟩ := exists_hyperbolic_partner_for_rad_vec hQ hu'Q hu'_not_S₀'
        (LinearMap.BilinForm.orthogonal_le
          (show T₀.map f ≤ LinearMap.range f by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩) hu'_orth)
      have hv_not_S : v ∉ S := fun hvS ↦ one_ne_zero <| by
        rw [← huv, polarBilin_symm]; exact huR.2 v hvS
      have hv'_not_S' : v' ∉ LinearMap.range f := fun hvS' ↦ one_ne_zero <| by
        rw [← huv', polarBilin_symm]; exact hu'_orth v' hvS'
      obtain ⟨F, hF_inj, hF_S, hF_decomp⟩ :=
        exists_span_singleton_extend_linearMap f hf_inj hv_not_S hv'_not_S'
      let S₁ : Submodule K V := S ⊔ (K ∙ v)
      have hF_Q : ∀ x : S₁, Q (F x) = Q x := fun x ↦ by
        obtain ⟨s, c, hx_eq, hFx_eq⟩ := hF_decomp x
        obtain ⟨l, hl, s₀, hs₀, hls⟩ :=
          Submodule.mem_sup.mp (hT₀.sup_eq_top ▸ Submodule.mem_top : s ∈ L ⊔ T₀)
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hl
        have hs_eq : (s : V) = s₀.1 + a • u := by
          simpa [← ha, add_comm] using (congrArg Subtype.val hls).symm
        have hfs_eq : f s = f s₀ + a • u' := by rw [← hls, map_add, ← ha, map_smul, add_comm]
        have hs₀_v : Q.polarBilin s₀.1 v = 0 :=
          polarBilin_symm Q s₀.1 v ▸ hv_orth s₀.1 ⟨s₀, hs₀, rfl⟩
        have hfs₀_v' : Q.polarBilin (f s₀) v' = 0 :=
          polarBilin_symm Q (f s₀) v' ▸ hv'_orth (f s₀)
            (Submodule.mem_map_of_mem (f := f) hs₀)
        have hs₀_u : Q.polarBilin s₀.1 u = 0 := polarBilin_symm Q s₀.1 u ▸ huR.2 s₀.1 s₀.2
        have hfs₀_u' : Q.polarBilin (f s₀) u' = 0 := (hf_B s₀ u_S).trans hs₀_u
        change Q (F x) = Q (x : V)
        rw [hFx_eq, hfs_eq, hx_eq, hs_eq, add_assoc, add_assoc,
          map_add_polarBilin Q (f s₀) (a • u' + c • v'),
          map_add_polarBilin Q s₀.1 (a • u + c • v),
          map_add_polarBilin Q (a • u') (c • v'),
          map_add_polarBilin Q (a • u) (c • v)]
        simp only [QuadraticMap.map_smul, smul_eq_mul, huQ, hvQ, hu'Q, hv'Q, mul_zero, zero_add,
          map_add, map_smul, LinearMap.smul_apply, hs₀_u, hs₀_v, huv,
          hfs₀_u', hfs₀_v', huv', mul_one, hf_Q s₀]
      have hR₁_lt :
          Module.finrank K ↥(S₁ ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S₁) < r := by
        let R₁ := S₁ ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S₁
        have hR₁_le : R₁ ≤ R := fun x ⟨hxS₁, hx_orth⟩ ↦ by
          obtain ⟨s, c, hx_eq, _⟩ := hF_decomp ⟨x, hxS₁⟩
          have hx_eq' : x = s.1 + c • v := hx_eq
          have hux := hx_orth u (Submodule.mem_sup_left huS)
          rw [hx_eq', map_add, map_smul, smul_eq_mul, polarBilin_symm Q u s.1, huR.2 s.1 s.2,
            huv, zero_add, mul_one] at hux
          exact ⟨by rw [hx_eq', hux, zero_smul, add_zero]; exact s.2,
            LinearMap.BilinForm.orthogonal_le le_sup_left hx_orth⟩
        have hu_not_R₁ : u ∉ R₁ := fun huR₁ ↦ one_ne_zero <| by
          have := huR₁.2 v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
          rwa [polarBilin_symm, huv] at this
        rw [← hr]
        exact Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hR₁_le fun h ↦ hu_not_R₁ (SetLike.ext_iff.mp h u |>.mpr huR))
      obtain ⟨Φ, hΦ⟩ := ih _ hR₁_lt S₁ F rfl hF_inj hF_Q
      exact ⟨Φ, fun x ↦ by rw [hΦ ⟨x.1, Submodule.mem_sup_left x.2⟩, hF_S]⟩
    · have hR_ne_bot : R ≠ ⊥ := fun h ↦ hr0 (by
        have h0 : Module.finrank K ↥R = 0 := by rw [h, finrank_bot]
        exact hr.symm.trans h0)
      have hr_lt_two : Module.finrank K ↥R < 2 := by
        by_contra h; push Not at h
        exact h_iso (exists_nonzero_isotropic_in_rad_of_two_le_finrank R
          (fun x hx y hy ↦ polarBilin_symm Q x y ▸ hx.2 y hy.1) h)
      obtain ⟨u, huR, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR_ne_bot
      have huQ : Q u ≠ 0 := fun hQ0 ↦ h_iso ⟨u, huR, hu0, hQ0⟩
      have huS : u ∈ S := huR.1
      have hle_u : K ∙ u ≤ R := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huR)
      have hR_eq_span : R = K ∙ u :=
        (Submodule.eq_of_le_of_finrank_le hle_u
          (by rw [finrank_span_singleton hu0]; omega)).symm
      let R_S : Submodule K ↥S := R.comap S.subtype
      obtain ⟨T₀, hT₀⟩ := Submodule.exists_isCompl R_S
      let S₀ : Submodule K V := T₀.map S.subtype
      have hS₀_le : S₀ ≤ S := Submodule.map_subtype_le S T₀
      have hS₀_rad : S₀ ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S₀ = ⊥ :=
        Submodule.eq_bot_iff _ |>.mpr fun x ⟨hxS₀, hx_orth₀⟩ ↦ by
        have hxS : x ∈ S := hS₀_le hxS₀
        have hx_orth : x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin S := fun y hy ↦ by
          obtain ⟨ry, hry, sy, hsy, hrys⟩ := Submodule.mem_sup.mp
            (hT₀.sup_eq_top ▸ Submodule.mem_top : (⟨y, hy⟩ : ↥S) ∈ R_S ⊔ T₀)
          have hy_eq : y = ry.1 + sy.1 := (congrArg Subtype.val hrys).symm
          have hry' : (ry : V) ∈ R := hry
          rw [hy_eq, map_add, LinearMap.add_apply, polarBilin_symm Q ry.1 x, hry'.2 x hxS,
            hx_orth₀ sy.1 ⟨sy, hsy, rfl⟩, add_zero]
        obtain ⟨t, ht, htx⟩ := hxS₀
        have htx' : (⟨x, hxS⟩ : ↥S) = t := Subtype.ext htx.symm
        have hmem : (⟨x, hxS⟩ : ↥S) ∈ R_S ⊓ T₀ := ⟨⟨hxS, hx_orth⟩, htx' ▸ ht⟩
        rw [hT₀.inf_eq_bot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
      obtain ⟨Φ₀, hΦ₀⟩ := ih 0 (Nat.pos_of_ne_zero hr0) S₀ (f ∘ₗ Submodule.inclusion hS₀_le)
        (by rw [hS₀_rad, finrank_bot]) (hf_inj.comp (Submodule.inclusion_injective hS₀_le))
        (fun _ ↦ hf_Q _)
      let f₁ : ↥S →ₗ[K] V := Φ₀.symm.toLinearEquiv.toLinearMap ∘ₗ f
      have hf₁_Q (x : ↥S) : Q (f₁ x) = Q x := by simp [f₁, hf_Q x]
      have hf₁_B (x y : ↥S) : Q.polarBilin (f₁ x) (f₁ y) = Q.polarBilin x y := by
        have h1 := hf₁_Q (x + y)
        rw [map_add, Submodule.coe_add, map_add_polarBilin, map_add_polarBilin,
          hf₁_Q x, hf₁_Q y] at h1
        exact add_left_cancel h1
      have hf₁_S₀ (s : ↥S₀) : f₁ ⟨s.1, hS₀_le s.2⟩ = s.1 := by
        change Φ₀.symm ((f ∘ₗ Submodule.inclusion hS₀_le) s) = s.1
        rw [← hΦ₀ s]; exact Φ₀.symm_apply_apply s.1
      let P₀ := LinearMap.BilinForm.orthogonal Q.polarBilin S₀
      have hS₀_compl : IsCompl S₀ P₀ :=
        (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (isAlt_polarBilin Q).isRefl).mpr
          (disjoint_iff.mpr hS₀_rad)
      let u₁ : V := f₁ ⟨u, huS⟩
      have hu_P₀ : u ∈ P₀ := LinearMap.BilinForm.orthogonal_le hS₀_le huR.2
      have hu₁_P₀ : u₁ ∈ P₀ := fun s hs ↦ by
        have hfs : f₁ ⟨s, hS₀_le hs⟩ = s := hf₁_S₀ ⟨s, hs⟩
        rw [← hfs, show Q.polarBilin (f₁ ⟨s, hS₀_le hs⟩) u₁ =
          Q.polarBilin (f₁ ⟨s, hS₀_le hs⟩) (f₁ ⟨u, huS⟩) from rfl, hf₁_B]
        exact hu_P₀ s hs
      have hu₁_ne : (⟨u₁, hu₁_P₀⟩ : ↥P₀) ≠ 0 := fun h0 ↦ huQ <| by
        have hu10 : u₁ = 0 := congrArg Subtype.val h0
        rw [← hf₁_Q ⟨u, huS⟩, show f₁ ⟨u, huS⟩ = u₁ from rfl, hu10, map_zero]
      have hu_ne : (⟨u, hu_P₀⟩ : ↥P₀) ≠ 0 := fun h0 ↦ hu0 (congrArg Subtype.val h0)
      obtain ⟨ψ, hψ⟩ := exists_orthogonalGroup_apply_eq_of_charTwo
        (restrict_orthogonal_polarBilin_nondegenerate hQ hS₀_compl) hu_ne hu₁_ne
        (by simpa using (hf₁_Q ⟨u, huS⟩).symm)
      let ψ_iso := orthogonalGroupEquivIsometryEquiv (Q.restrict P₀) ψ
      let d := IsometryEquiv.prodRestrictOrthogonal Q S₀ hS₀_compl
      let Ψ : Q.IsometryEquiv Q := d.symm.trans (((IsometryEquiv.refl _).prod ψ_iso).trans d)
      refine ⟨Ψ.trans Φ₀, fun x ↦ ?_⟩
      obtain ⟨rx, hrx, sx, hsx, hxs⟩ := Submodule.mem_sup.mp
        (hT₀.sup_eq_top ▸ Submodule.mem_top : x ∈ R_S ⊔ T₀)
      have hrx_u : rx.1 ∈ K ∙ u := hR_eq_span ▸ Submodule.mem_comap.mp hrx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrx_u
      have hx_eq : (x : V) = sx.1 + c • u := by
        simpa [← hc, add_comm] using (congrArg Subtype.val hxs).symm
      have hsx_S₀ : sx.1 ∈ S₀ := ⟨sx, hsx, rfl⟩
      let sx₀ : ↥S₀ := ⟨sx.1, hsx_S₀⟩
      let u_P₀ : ↥P₀ := ⟨u, hu_P₀⟩
      let u₁_P₀ : ↥P₀ := ⟨u₁, hu₁_P₀⟩
      have hΨ_sx : Ψ sx.1 = sx.1 := by
        have hd1 : d.symm sx.1 = (sx₀, 0) := d.symm_apply_eq.mpr (by simp [d, sx₀])
        have hp0 : ((IsometryEquiv.refl (Q.restrict S₀)).prod ψ_iso) (sx₀, 0) = (sx₀, 0) :=
          Prod.ext rfl (map_zero ψ_iso)
        change d (((IsometryEquiv.refl (Q.restrict S₀)).prod ψ_iso) (d.symm sx.1)) = sx.1
        rw [hd1, hp0]; simp [d, sx₀]
      have hΨ_u : Ψ u = u₁ := by
        have hd1 : d.symm u = (0, u_P₀) := d.symm_apply_eq.mpr (by simp [d, u_P₀])
        have hψ_iso : ψ_iso u_P₀ = u₁_P₀ := by simpa [ψ_iso] using hψ
        have hpu : ((IsometryEquiv.refl (Q.restrict S₀)).prod ψ_iso) (0, u_P₀) = (0, u₁_P₀) :=
          Prod.ext rfl hψ_iso
        change d (((IsometryEquiv.refl (Q.restrict S₀)).prod ψ_iso) (d.symm u)) = u₁
        rw [hd1, hpu]; simp [d, u₁_P₀]
      have hx_sub : x = ⟨sx.1, hS₀_le hsx_S₀⟩ + c • ⟨u, huS⟩ := Subtype.ext hx_eq
      have hΦ₀_sx : Φ₀ sx.1 = f ⟨sx.1, hS₀_le hsx_S₀⟩ := hΦ₀ sx₀
      rw [IsometryEquiv.trans_apply, hx_eq, map_add, map_smul, hΨ_sx, hΨ_u, map_add, map_smul,
        hΦ₀_sx, show Φ₀ u₁ = f ⟨u, huS⟩ from Φ₀.apply_symm_apply _,
        ← map_smul, ← map_add, ← hx_sub]

/-- **Characteristic-two Witt extension theorem (linear-map form)**: over any perfect field `K`
of characteristic `2`, every injective `Q`-preserving linear map `f : S →ₗ[K] V` from a subspace
`S ≤ V` into a finite-dimensional quadratic space `(V, Q)` with nondegenerate polar form extends
to a self-isometry `Φ : Q.IsometryEquiv Q`. -/
theorem exists_isometryEquiv_extend_of_charTwo {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf_inj : Function.Injective f) (hf_Q : ∀ x : S, Q (f x) = Q x) :
    ∃ Φ : Q.IsometryEquiv Q, ∀ x : S, Φ (x : V) = f x :=
  witt_extension_charTwo_aux hQ
    (Module.finrank K ↥(S ⊓ LinearMap.BilinForm.orthogonal Q.polarBilin S)) S f rfl hf_inj hf_Q

/-- **Characteristic-two Witt extension theorem into `O(Q)`**: every injective `Q`-preserving
linear map `f : S →ₗ[K] V` extends to an element of `TauCeti.QuadraticMap.orthogonalGroup Q`. -/
theorem exists_orthogonalGroup_extend_of_charTwo {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf_inj : Function.Injective f) (hf_Q : ∀ x : S, Q (f x) = Q x) :
    ∃ Φ : orthogonalGroup Q, ∀ x : S, (Φ : V ≃ₗ[K] V) (x : V) = f x := by
  obtain ⟨Φ, hΦ⟩ := exists_isometryEquiv_extend_of_charTwo hQ f hf_inj hf_Q
  exact ⟨(orthogonalGroupEquivIsometryEquiv Q).symm Φ, fun x ↦ by simpa using hΦ x⟩

end CharTwoWittExtension

end QuadraticForm

namespace QuadraticMap

/-- **Characteristic-two Witt extension theorem (`IsometryEquiv` form)**: over any perfect field `K`
of characteristic `2`, any isometric equivalence `f : (Q.restrict W).IsometryEquiv (Q.restrict W')`
between subspaces of a finite-dimensional quadratic space `(V, Q)` with nondegenerate polar form
extends to a global isometric equivalence `Φ : Q.IsometryEquiv Q`. -/
theorem IsometryEquiv.exists_extension_of_charTwo {K V : Type*} [Field K] [CharP K 2]
    [PerfectField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {W W' : Submodule K V}
    (f : (Q.restrict W).IsometryEquiv (Q.restrict W')) :
    ∃ Φ : Q.IsometryEquiv Q, ∀ x : W, Φ (x : V) = (f x : V) :=
  QuadraticForm.exists_isometryEquiv_extend_of_charTwo hQ
    (W'.subtype ∘ₗ f.toLinearEquiv.toLinearMap)
    (W'.injective_subtype.comp f.injective) (fun x ↦ f.map_app x)

end QuadraticMap
