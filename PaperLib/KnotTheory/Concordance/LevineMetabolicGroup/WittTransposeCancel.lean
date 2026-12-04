module

public import PaperLib.KnotTheory.Slice.Metabolic

import PaperLib.KnotTheory.Concordance.LevineAlgebraicGroup.MetabolicSeifertTristramLevineHom

/-!
# Transpose Concordance for Integral Seifert Matrices

This module proves Levine's transpose concordance theorem showing that `V ⊕ (-Vᵀ)` is metabolic
whenever `V : Matrix ι ι ℤ` has nondegenerate alternating Seifert intersection form
`(V - Vᵀ).det ≠ 0`, and deduces that every such integral square matrix is algebraically concordant
to its transpose under standard Lean axioms.

## Main results

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.isMetabolicSeifertMatrix_fromBlocks_neg_transpose`:
  metabolicity of `Matrix.fromBlocks V 0 0 (-Vᵀ)` when `(V - Vᵀ).det ≠ 0`.
- `PaperLib.KnotTheory.ConcordanceUnknotLegend.algebraicallyConcordant_transpose`: transpose
  concordance for any integral square matrix with `(X.2 - X.2ᵀ).det ≠ 0`.

## References

- J. Levine, *Knot cobordism groups in codimension two*, Comment. Math. Helv. **44** (1969),
  229–244.
- J. Levine, *Invariants of knot cobordism*, Invent. Math. **8** (1969), 98–110.
-/

public section

open Matrix
open TauCeti.KnotTheory

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

/-! ### Transpose concordance `[V] = [Vᵀ]` -/
section TransposeConcordance
open Module (finrank finrank_fintype_fun_eq_card finrank_prod)
open LinearMap (BilinForm)

private lemma orthogonal_top_eq_bot_of_nondegenerate {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] {B : BilinForm K E} (hB : B.Nondegenerate) (hRefl : B.IsRefl) :
    B.orthogonal ⊤ = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ hx ↦
  hB.1 _ fun y ↦ hRefl.eq_zero ((BilinForm.mem_orthogonal_iff.mp hx) y trivial)

private lemma finrank_add_finrank_orthogonal_eq {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {B : BilinForm K E} (hB : B.Nondegenerate)
    (hRefl : B.IsRefl) (W : Submodule K E) :
    finrank K W + finrank K (B.orthogonal W) = finrank K E := by
  have h := BilinForm.finrank_add_finrank_orthogonal hRefl W
  rwa [orthogonal_top_eq_bot_of_nondegenerate hB hRefl, inf_bot_eq, finrank_bot, add_zero] at h

private lemma rat_bilin_nondegenerate_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hdet : (M - Mᵀ).det ≠ 0) :
    (toLinearMap₂' ℚ (S₁ := ℚ) (S₂ := ℚ) ((M - Mᵀ).map ((↑) : ℤ → ℚ))).Nondegenerate := by
  let b := Pi.basisFun ℚ ι
  let B : BilinForm ℚ (ι → ℚ) := toLinearMap₂' ℚ ((M - Mᵀ).map ((↑) : ℤ → ℚ))
  refine BilinForm.nondegenerate_of_det_ne_zero B b ?_
  have hmat : BilinForm.toMatrix b B = (M - Mᵀ).map ((↑) : ℤ → ℚ) := by
    ext i j; rw [BilinForm.toMatrix_apply, toLinearMap₂'_apply']
    simp [b, dotProduct, mulVec, Pi.single_apply]
  rw [hmat, show (M - Mᵀ).map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix (M - Mᵀ) from rfl,
    ← RingHom.map_det, Int.coe_castRingHom]; exact Int.cast_ne_zero.mpr hdet

private lemma rat_skew_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (x y : ι → ℚ) : (toLinearMap₂' ℚ (S₁ := ℚ) (S₂ := ℚ) ((M - Mᵀ).map ((↑) : ℤ → ℚ))) x y =
      x ⬝ᵥ (M.map ((↑) : ℤ → ℚ)) *ᵥ y - y ⬝ᵥ (M.map ((↑) : ℤ → ℚ)) *ᵥ x := by
  rw [toLinearMap₂'_apply']; simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Int.cast_sub, sub_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ x i * ((M j i : ℚ) * y j))]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bilin_liftQ_aux {E : Type*} [AddCommGroup E] [Module ℚ E]
    (W : BilinForm ℚ E) (M : Submodule ℚ E) (U0 : Submodule ℚ M)
    (hL : ∀ u ∈ U0, ∀ y : M, W u.1 y.1 = 0) (hR : ∀ x : M, ∀ u ∈ U0, W x.1 u.1 = 0) :
    ∃ W' : BilinForm ℚ (↥M ⧸ U0), ∀ x y : M, W' (U0.mkQ x) (U0.mkQ y) = W x.1 y.1 := by
  let rF (x : M) := U0.liftQ (W.restrict M x) fun u hu ↦ LinearMap.mem_ker.mpr (hR x u hu)
  have hExt {f g : (↥M ⧸ U0) →ₗ[ℚ] ℚ} (h : ∀ y : M, f (U0.mkQ y) = g (U0.mkQ y)) : f = g :=
    LinearMap.ext fun q ↦ by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U0 q; exact h y
  let rL : M →ₗ[ℚ] ((↥M ⧸ U0) →ₗ[ℚ] ℚ) :=
    ⟨⟨rF, fun _ _ ↦ hExt fun _ ↦ by simp [rF]⟩, fun _ _ ↦ hExt fun _ ↦ by simp [rF]⟩
  exact ⟨U0.liftQ rL fun u hu ↦ hExt fun y ↦ by simpa [rL, rF] using hL u hu y,
    fun x y ↦ by simp [rL, rF]⟩

open Polynomial (aeval X aeval_X) in
private lemma aeval_skew_adjoint {E : Type*} [AddCommGroup E] [Module ℚ E]
    (Ω Q : BilinForm ℚ E) (A : E →ₗ[ℚ] E) (hΩ_alt : Ω.IsAlt) (hQ_symm : Q.IsSymm)
    (hAQ : ∀ x y : E, Ω (A x) y = Q x y) : ∀ p : Polynomial ℚ, ∀ x y : E,
      Ω (aeval A p x) y = Ω x (aeval (-A) p y) ∧ Q (aeval A p x) y = Q x (aeval (-A) p y) := by
  have hΩA (x y) : Ω (A x) y = -Ω x (A y) := by rw [hAQ, hQ_symm.eq, ← hAQ, ← hΩ_alt.neg_eq]
  have hQA (x y) : Q (A x) y = -Q x (A y) := by rw [hQ_symm.eq, ← hAQ, ← hΩ_alt.neg_eq, hAQ]
  intro p; induction p using Polynomial.induction_on with
  | C a => intro x y; simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    intro x y; simp only [map_add, LinearMap.add_apply]
    exact ⟨by rw [(hp x y).1, (hq x y).1], by rw [(hp x y).2, (hq x y).2]⟩
  | monomial n a hn =>
    intro x y
    rw [show aeval A (Polynomial.C a * X ^ (n + 1)) = aeval A (Polynomial.C a * X ^ n) * A by
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X],
      show aeval (-A) (Polynomial.C a * X ^ (n + 1)) = (-A) * aeval (-A) (Polynomial.C a * X ^ n)
        by rw [show Polynomial.C a * X ^ (n + 1) = X * (Polynomial.C a * X ^ n) by ring, map_mul,
          aeval_X]]
    have ih1 := hn (A x) y
    exact ⟨by change Ω (aeval A _ (A x)) y = _; rw [ih1.1]; simp [hΩA x _],
      by change Q (aeval A _ (A x)) y = _; rw [ih1.2]; simp [hQA x _]⟩

open Polynomial (aeval X aeval_X aeval_comp) in
private lemma aeval_neg_bilin_symm {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (A : E →ₗ[ℚ] E) (v : E)
    (hAdj : ∀ p : Polynomial ℚ, ∀ x y : E, B (aeval A p x) y = B x (aeval (-A) p y))
    (p q : Polynomial ℚ) :
    B (aeval (-A) q v) (aeval (-A) p v) = B (aeval A p v) (aeval A q v) := by
  rw [← hAdj p (aeval (-A) q v) v]
  have hcomm : aeval A p (aeval (-A) q v) = aeval (-A) q (aeval A p v) := by
    rw [show aeval (-A) q = aeval A (q.comp (-X)) by simp [aeval_comp]]
    change (aeval A p * aeval A _) v = (aeval A _ * aeval A p) v
    rw [← map_mul, mul_comm p, map_mul]
  have h2 := hAdj (q.comp (-X)) (aeval A p v) v
  simp only [aeval_comp, map_neg, aeval_X, neg_neg] at h2; rwa [hcomm]

private lemma bilin_eq_zero_of_ortho {E : Type*} [AddCommGroup E] [Module ℚ E]
    {W : BilinForm ℚ E} {A : E →ₗ[ℚ] E}
    (hW : ∀ x y : E, 2 * W x y = (W + W.flip) x y + (W - W.flip) x y)
    (hΩ_refl : (W - W.flip).IsRefl) (hQ_symm : (W + W.flip).IsSymm)
    (hAQ : ∀ x y : E, (W - W.flip) (A x) y = (W + W.flip) x y) {x y : E}
    (h1 : (W - W.flip) x y = 0) (h2 : (W - W.flip) (A x) y = 0) : W x y = 0 ∧ W y x = 0 :=
  ⟨by linarith [hW x y, hAQ x y], by linarith [hW y x, hAQ x y, hQ_symm.eq y x, hΩ_refl.eq_zero h1]⟩

open Polynomial (aeval X aeval_X aeval_comp) in
open LinearMap.BilinForm (mem_orthogonal_iff orthogonal_orthogonal) in
open Submodule.Quotient (mk_surjective mk_eq_zero) in
private lemma exists_half_dim_isotropic_prod_of_nondeg_alt :
    ∀ (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E],
      finrank ℚ E ≤ n → ∀ (W : BilinForm ℚ E), (W - W.flip).Nondegenerate →
        ∃ L : Submodule ℚ (E × E),
          finrank ℚ L = finrank ℚ E ∧ ∀ p ∈ L, ∀ q ∈ L, W p.1 q.1 = W q.2 p.2
  | 0, E, _, _, _, hdim, _, _ => ⟨⊥, by simp [Nat.eq_zero_of_le_zero hdim],
      fun _ hp _ hq ↦ by obtain rfl := hp; obtain rfl := hq; rfl⟩
  | n + 1, E, _, _, _, hdim, W, hΩ => by
      by_cases hE0 : finrank ℚ E = 0
      · exact ⟨⊥, by simp [hE0], fun _ hp _ hq ↦ by obtain rfl := hp; obtain rfl := hq; rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := not_forall.mp fun h0 ↦ hE0 <|
        have : Subsingleton E := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
        Module.finrank_zero_of_subsingleton
      let Ω := W - W.flip; let Q := W + W.flip; have hΩ_alt : Ω.IsAlt := fun x ↦ by simp [Ω]
      have hΩ_refl := hΩ_alt.isRefl; have hQ_symm : Q.IsSymm := ⟨fun _ _ ↦ by simp [Q, add_comm]⟩
      have hW_decomp (x y : E) : 2 * W x y = Q x y + Ω x y := by
        simp only [Q, Ω, BilinForm.add_apply, BilinForm.sub_apply, BilinForm.flip_apply]; ring
      let A : E →ₗ[ℚ] E := (Ω.toDual hΩ).symm.toLinearMap.comp Q
      have hAQ (x y : E) : Ω (A x) y = Q x y := by
        change ((Ω.toDual hΩ) ((Ω.toDual hΩ).symm (Q x))) y = _; rw [(Ω.toDual hΩ).apply_symm_apply]
      have hAdj := aeval_skew_adjoint Ω Q A hΩ_alt hQ_symm hAQ
      let Φ : Polynomial ℚ →ₗ[ℚ] E := ⟨⟨fun p ↦ aeval A p v, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
      let U := LinearMap.range Φ; have hvU : v ∈ U := ⟨1, by simp [Φ]⟩
      have hU_inv : ∀ u ∈ U, A u ∈ U := by rintro _ ⟨p, rfl⟩; exact ⟨X * p, by simp [Φ, map_mul]⟩
      have hUperp_inv : ∀ w ∈ Ω.orthogonal U, A w ∈ Ω.orthogonal U := fun w hw ↦ by
        rw [mem_orthogonal_iff] at hw ⊢; intro u hu
        have h1 := (hAdj X u w).1; simp only [aeval_X, map_neg, LinearMap.neg_apply] at h1
        linarith [hw (A u) (hU_inv u hu)]
      let U0 := U ⊓ Ω.orthogonal U; by_cases hU0_ne : U0 = ⊥
      · have hU_pos : 0 < finrank ℚ U := Nat.pos_of_ne_zero fun h0 ↦
          hv (by rwa [Submodule.finrank_eq_zero.mp h0] at hvU); let M := Ω.orthogonal U
        have hM_le : finrank ℚ M ≤ n := by
          have hs := finrank_add_finrank_orthogonal_eq hΩ hΩ_refl U
          change finrank ℚ U + finrank ℚ M = finrank ℚ E at hs; omega
        have hWM_nd : (W.restrict M - (W.restrict M).flip).Nondegenerate :=
          have hL (x : M) (hx : ∀ y : M, (W.restrict M - (W.restrict M).flip) x y = 0) : x = 0 := by
            have hxU : x.1 ∈ Ω.orthogonal M :=
              mem_orthogonal_iff.mpr fun y hy ↦ hΩ_refl.eq_zero (hx ⟨y, hy⟩)
            rw [orthogonal_orthogonal hΩ hΩ_refl U] at hxU
            exact Subtype.ext (by have hm : x.1 ∈ U0 := ⟨hxU, x.2⟩; rwa [hU0_ne] at hm)
          ⟨hL, fun y hy ↦ hL y fun x ↦ hΩ_refl.eq_zero (hy x)⟩
        obtain ⟨LP, hLP_dim, hLP_iso⟩ :=
          exists_half_dim_isotropic_prod_of_nondeg_alt n hM_le (W.restrict M) hWM_nd
        let g : Polynomial ℚ →ₗ[ℚ] E × E :=
          Φ.prod ⟨⟨fun p ↦ aeval (-A) p v, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
        let LU : Submodule ℚ (E × E) := LinearMap.range g
        have hLU_U : LU ≤ U.prod U := by
          rintro _ ⟨p, rfl⟩; exact ⟨⟨p, rfl⟩, ⟨p.comp (-X), by simp [Φ, g, aeval_comp]⟩⟩
        let fstLU : ↥LU →ₗ[ℚ] ↥U :=
          ⟨⟨fun z ↦ ⟨z.1.1, (hLU_U z.2).1⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        have hLU_dim : finrank ℚ LU = finrank ℚ U := (LinearEquiv.ofBijective fstLU
          ⟨(injective_iff_map_eq_zero fstLU).mpr fun ⟨_, p, rfl⟩ hp ↦ by
            have hp0 : Φ p = 0 := congrArg Subtype.val hp
            have hOrth : aeval (-A) p v ∈ Ω.orthogonal U := by
              rw [mem_orthogonal_iff]; rintro _ ⟨q, rfl⟩; have h1 := (hAdj p (Φ q) v).1
              have hcomm : aeval A p (Φ q) = aeval A q (Φ p) := by
                change (aeval A p * aeval A q) v = (aeval A q * aeval A p) v
                rw [← map_mul, mul_comm p q, map_mul]
              rw [hcomm, hp0, map_zero, map_zero] at h1; exact h1.symm
            exact Subtype.ext (Prod.ext hp0 (by
              have hm : aeval (-A) p v ∈ U0 := ⟨(hLU_U ⟨p, rfl⟩).2, hOrth⟩; rwa [hU0_ne] at hm)),
            fun ⟨_, p, rfl⟩ ↦ ⟨⟨g p, p, rfl⟩, rfl⟩⟩).finrank_eq
        let iM2 := M.subtype.prodMap M.subtype; let L := LU ⊔ LP.map iM2
        have hL_disj : Disjoint LU (LP.map iM2) := by
          rw [Submodule.disjoint_def]; rintro ⟨x, y⟩ hxLU ⟨⟨m1, m2⟩, _, h2⟩
          simp only [iM2, LinearMap.prodMap_apply, Submodule.coe_subtype, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl⟩; have hxy := hLU_U hxLU
          exact Prod.ext (by have hx : (m1 : E) ∈ U0 := ⟨hxy.1, m1.2⟩; rwa [hU0_ne] at hx)
            (by have hy : (m2 : E) ∈ U0 := ⟨hxy.2, m2.2⟩; rwa [hU0_ne] at hy)
        have hL_dim : finrank ℚ L = finrank ℚ E := by
          have hG := Submodule.finrank_sup_add_finrank_inf_eq LU (LP.map iM2)
          rwa [hL_disj.eq_bot, finrank_bot, add_zero, (LP.equivMapOfInjective iM2
            (Subtype.val_injective.prodMap Subtype.val_injective)).symm.finrank_eq,
            hLU_dim, hLP_dim, finrank_add_finrank_orthogonal_eq hΩ hΩ_refl U] at hG
        have hcross (u) (hu : u ∈ U) (w) (hw : w ∈ M) : W u w = 0 ∧ W w u = 0 :=
          bilin_eq_zero_of_ortho hW_decomp hΩ_refl hQ_symm hAQ
            ((mem_orthogonal_iff.mp hw) u hu) ((mem_orthogonal_iff.mp hw) (A u) (hU_inv u hu))
        refine ⟨L, hL_dim, fun p hp q hq ↦ ?_⟩
        rcases Submodule.mem_sup.mp hp with ⟨_, ⟨r1, rfl⟩, _, ⟨⟨w1, z1⟩, hwz1, rfl⟩, rfl⟩
        rcases Submodule.mem_sup.mp hq with ⟨_, ⟨r2, rfl⟩, _, ⟨⟨w2, z2⟩, hwz2, rfl⟩, rfl⟩
        have hUU : W (g r1).1 (g r2).1 = W (g r2).2 (g r1).2 := by
          have hΩ_eq := aeval_neg_bilin_symm Ω A v (fun r a b ↦ (hAdj r a b).1) r1 r2
          have hQ_eq := aeval_neg_bilin_symm Q A v (fun r a b ↦ (hAdj r a b).2) r1 r2
          change Ω (g r2).2 (g r1).2 = Ω (g r1).1 (g r2).1 at hΩ_eq
          change Q (g r2).2 (g r1).2 = Q (g r1).1 (g r2).1 at hQ_eq
          linarith [hW_decomp (g r2).2 (g r1).2, hW_decomp (g r1).1 (g r2).1]
        have h1U := hLU_U ⟨r1, rfl⟩; have h2U := hLU_U ⟨r2, rfl⟩
        simp only [iM2, Prod.fst_add, Prod.snd_add, LinearMap.prodMap_apply,
          Submodule.coe_subtype, map_add, LinearMap.add_apply]
        rw [(hcross _ h1U.1 w2.1 w2.2).1, (hcross _ h2U.1 w1.1 w1.2).2,
          (hcross _ h2U.2 z1.1 z1.2).1, (hcross _ h1U.2 z2.1 z2.2).2]
        have hMM : W w1.1 w2.1 = W z2.1 z1.1 := hLP_iso (w1, z1) hwz1 (w2, z2) hwz2
        linarith [hUU, hMM]
      · have hU0_pos : 0 < finrank ℚ U0 :=
          Nat.pos_of_ne_zero fun h0 ↦ hU0_ne (Submodule.finrank_eq_zero.mp h0)
        have hU0_inv : ∀ u ∈ U0, A u ∈ U0 := fun u hu ↦ ⟨hU_inv u hu.1, hUperp_inv u hu.2⟩
        let M := Ω.orthogonal U0; let U0' : Submodule ℚ M := U0.comap M.subtype
        have hU0'_dim : finrank ℚ U0' = finrank ℚ U0 := by
          rw [← Submodule.finrank_map_subtype_eq M U0', Submodule.map_comap_eq_of_le
            ((Submodule.range_subtype M).symm ▸ fun _ hu ↦ mem_orthogonal_iff.mpr fun _ hw ↦
              (mem_orthogonal_iff.mp hu.2) _ hw.1)]
        have hW_LR (u) (hu : u ∈ U0') (y : M) : W u.1 y.1 = 0 ∧ W y.1 u.1 = 0 :=
          bilin_eq_zero_of_ortho hW_decomp hΩ_refl hQ_symm hAQ ((mem_orthogonal_iff.mp y.2) u.1 hu)
            ((mem_orthogonal_iff.mp y.2) (A u.1) (hU0_inv u.1 hu))
        obtain ⟨W', hW'_eval⟩ := bilin_liftQ_aux W M U0'
          (fun u hu y ↦ (hW_LR u hu y).1) (fun x u hu ↦ (hW_LR u hu x).2)
        have hM_sum := finrank_add_finrank_orthogonal_eq hΩ hΩ_refl U0
        change finrank ℚ U0 + finrank ℚ M = finrank ℚ E at hM_sum
        have hE'_sum := Submodule.finrank_quotient_add_finrank U0'
        have hE'_le : finrank ℚ (↥M ⧸ U0') ≤ n := by omega
        have hΩ'_alt : (W' - W'.flip).IsAlt := fun x' ↦ by simp
        have hRefl' := hΩ'_alt.isRefl
        have hΩ'_nd : (W' - W'.flip).Nondegenerate :=
          have hL (x' : ↥M ⧸ U0') (hx' : ∀ y' : ↥M ⧸ U0', (W' - W'.flip) x' y' = 0) : x' = 0 := by
            obtain ⟨x, rfl⟩ := mk_surjective U0' x'
            change U0'.mkQ x = 0; rw [Submodule.mkQ_apply, mk_eq_zero]
            have hxM : x.1 ∈ Ω.orthogonal M := mem_orthogonal_iff.mpr fun y hy ↦ by
              have h0 := hx' (U0'.mkQ ⟨y, hy⟩)
              change W' (U0'.mkQ x) (U0'.mkQ ⟨y, hy⟩) - W' (U0'.mkQ ⟨y, hy⟩) (U0'.mkQ x) = 0 at h0
              rw [hW'_eval, hW'_eval] at h0; exact hΩ_refl.eq_zero h0
            rwa [orthogonal_orthogonal hΩ hΩ_refl U0] at hxM
          ⟨hL, fun y' hy' ↦ hL y' fun x' ↦ hRefl'.eq_zero (hy' x')⟩
        obtain ⟨L', hL'_dim, hL'_iso⟩ :=
          exists_half_dim_isotropic_prod_of_nondeg_alt n hE'_le W' hΩ'_nd
        let q2 := U0'.mkQ.prodMap U0'.mkQ; let i2 := M.subtype.prodMap M.subtype
        let L : Submodule ℚ (E × E) := (L'.comap q2).map i2
        have hL_dim : finrank ℚ L = finrank ℚ E := by
          rw [((L'.comap q2).equivMapOfInjective i2
            (Subtype.val_injective.prodMap Subtype.val_injective)).symm.finrank_eq]
          let f : ↥(L'.comap q2) →ₗ[ℚ] (↥M ⧸ U0') × (↥M ⧸ U0') := q2.comp (L'.comap q2).subtype
          have hrf : LinearMap.range f = L' := by
            ext ⟨z1, z2⟩; refine ⟨fun ⟨⟨_, hw⟩, h⟩ ↦ h ▸ hw, fun hz ↦ ?_⟩
            obtain ⟨x, rfl⟩ := U0'.mkQ_surjective z1; obtain ⟨y, rfl⟩ := U0'.mkQ_surjective z2
            exact ⟨⟨(x, y), hz⟩, rfl⟩
          let ek : LinearMap.ker f ≃ₗ[ℚ] ↥U0' × ↥U0' :=
            { toFun := fun ⟨⟨⟨x, y⟩, _⟩, hxy⟩ ↦ (⟨x, (mk_eq_zero U0').mp (congrArg Prod.fst hxy)⟩,
                ⟨y, (mk_eq_zero U0').mp (congrArg Prod.snd hxy)⟩)
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
              invFun := fun ⟨x, y⟩ ↦
                let hx0 : U0'.mkQ x.1 = 0 := (mk_eq_zero U0').mpr x.2
                let hy0 : U0'.mkQ y.1 = 0 := (mk_eq_zero U0').mpr y.2
                ⟨⟨(x.1, y.1), by change (U0'.mkQ x.1, U0'.mkQ y.1) ∈ L'
                                 rw [hx0, hy0]; exact zero_mem _⟩,
                  by change (U0'.mkQ x.1, U0'.mkQ y.1) = (0, 0); rw [hx0, hy0]⟩ }
          have hRN := LinearMap.finrank_range_add_finrank_ker f
          rw [hrf, ek.finrank_eq.trans finrank_prod, hL'_dim] at hRN; omega
        refine ⟨L, hL_dim, fun p hp q hq ↦ ?_⟩
        rcases Submodule.mem_map.mp hp with ⟨⟨x1, y1⟩, h1, rfl⟩
        rcases Submodule.mem_map.mp hq with ⟨⟨x2, y2⟩, h2, rfl⟩
        have h1' := hL'_iso (q2 (x1, y1)) h1 (q2 (x2, y2)) h2
        change W' (U0'.mkQ x1) (U0'.mkQ x2) = W' (U0'.mkQ y2) (U0'.mkQ y1) at h1'
        rwa [hW'_eval, hW'_eval] at h1'

/-- **Transpose concordance**: for every square matrix `V : Matrix ι ι ℤ` with
`(V - Vᵀ).det ≠ 0`, `fromBlocks V 0 0 (-Vᵀ)` is metabolic (so `[Vᵀ] = [V]` in `𝒢_ℤ`). -/
theorem isMetabolicSeifertMatrix_fromBlocks_neg_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hdet : (V - Vᵀ).det ≠ 0) :
    IsMetabolicSeifertMatrix (Matrix.fromBlocks V 0 0 (-Vᵀ)) := by
  let W : BilinForm ℚ (ι → ℚ) := toLinearMap₂' ℚ (V.map ((↑) : ℤ → ℚ))
  have hΩ : (W - W.flip).Nondegenerate := by
    convert rat_bilin_nondegenerate_of_det_ne_zero hdet using 1
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    change W x y - W y x = _; dsimp only [W]
    rw [toLinearMap₂'_apply', toLinearMap₂'_apply']; exact (rat_skew_apply V x y).symm
  obtain ⟨L, hL_dim, hL_iso⟩ :=
    exists_half_dim_isotropic_prod_of_nondeg_alt (finrank ℚ (ι → ℚ)) le_rfl W hΩ
  let eProd := LinearEquiv.sumArrowLequivProdArrow ι ι ℚ ℚ
  let L' : Submodule ℚ (ι ⊕ ι → ℚ) := L.map eProd.symm.toLinearMap
  have hL'_dim : finrank ℚ L' = Fintype.card ι := by
    rw [eProd.symm.finrank_map_eq L, hL_dim, finrank_fintype_fun_eq_card]
  refine (KnotTheory.ConcordanceTorusVassiliev.isMetabolicSeifertMatrix_iff_map_rat _).mpr
    ((KnotTheory.ConcordanceTorusVassiliev.isMetabolicSeifertMatrix_iff_exists_halfRank_isotropic
      _).mpr ⟨L', by rw [Fintype.card_sum, two_mul, hL'_dim], fun x hx y hy ↦ ?_⟩)
  rcases Submodule.mem_map.mp hx with ⟨⟨p₁, p₂⟩, hp, rfl⟩
  rcases Submodule.mem_map.mp hy with ⟨⟨q₁, q₂⟩, hq, rfl⟩
  have hmul : eProd.symm (p₁, p₂) ⬝ᵥ
      ((fromBlocks V 0 0 (-Vᵀ)).map (Int.castRingHom ℚ)) *ᵥ eProd.symm (q₁, q₂) =
      W p₁ q₁ - W q₂ p₂ := by
    simp only [eProd, W, toLinearMap₂'_apply', dotProduct, mulVec, Fintype.sum_sum_type,
      Matrix.map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Int.coe_castRingHom, Int.cast_zero, Int.cast_neg, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]
    have h2 : ∑ i : ι, p₂ i * ∑ j : ι, (-(V j i : ℚ)) * q₂ j =
        -(∑ i : ι, q₂ i * ∑ j : ι, (V i j : ℚ) * p₂ j) := by
      simp only [neg_mul, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ p₂ i * ((V j i : ℚ) * q₂ j))]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2]; ring
  change eProd.symm (p₁, p₂) ⬝ᵥ ((fromBlocks V 0 0 (-Vᵀ)).map (Int.castRingHom ℚ)) *ᵥ
    eProd.symm (q₁, q₂) = 0
  rw [hmul, hL_iso (p₁, p₂) hp (q₁, q₂) hq, sub_self]

/-- Every integral square matrix `X` with `(X.2 - X.2ᵀ).det ≠ 0` is algebraically concordant
to its transpose. -/
theorem algebraicallyConcordant_transpose (X : IntegralSquareMatrix)
    (hX : (X.2 - X.2ᵀ).det ≠ 0) :
    IntegralSquareMatrix.AlgebraicallyConcordant X (IntegralSquareMatrix.transpose X) := by
  rcases X with ⟨n, V⟩
  rw [IntegralSquareMatrix.algebraicallyConcordant_iff, IntegralSquareMatrix.transpose_mk,
    IntegralSquareMatrix.neg_mk, IntegralSquareMatrix.orthogonalSum_mk]
  exact ((isMetabolicSeifertMatrix_fromBlocks_neg_transpose hX).submatrix_equiv
    finSumFinEquiv.symm).isAlgebraicallySlice

end TransposeConcordance

end PaperLib.KnotTheory.ConcordanceUnknotLegend
