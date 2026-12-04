module

public import PaperLib.Analysis.OperatorSpace.BipartiteSeparability
public import PaperLib.Analysis.OperatorSpace.BipartiteSchur

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Rank-Five PPT Separability on `Fin 2 × Fin 3`

Rank-reduction theorem for positive partial transpose (`Matrix.IsPPT`) matrices on
`Fin 2 × Fin 3` with PPT rank sum `pptRankSum W ≥ 9`: every such matrix reduces to a strictly
smaller `pptRankSum` (or reduces directly to `Fin 2 × Fin 2` via kernel reduction) and is
therefore separable whenever all PPT matrices of strictly smaller `pptRankSum` are separable.

## Main declarations

* `Matrix.isSeparableMatrix_of_isPPT_finTwo_finThree_rank_ge_five`:
  if `W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ` is `IsPPT` with `9 ≤ pptRankSum W` and every
  `IsPPT` matrix of strictly smaller `pptRankSum` is separable, then `W.IsSeparableMatrix`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Rank bounds, low-rank kernel reduction, and codimension-one range characterization -/

private lemma rank_finTwo_finThree_le (A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    A.rank ≤ 6 := by
  simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
    Submodule.finrank_le (LinearMap.range A.mulVecLin)

private lemma prodVec_mem_ker_of_finThree_rank_le_three
    {A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hrk : A.rank ≤ 3) :
    ∃ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ A *ᵥ prodVec x y = 0 := by
  have hker : 3 ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [← Matrix.rank] at hrn
    simp [Module.finrank_fintype_fun_eq_card] at hrn
    omega
  obtain ⟨x, y, hx, hy, hmem⟩ :=
    exists_prodVec_mem_of_finrank_ge (by decide : 0 < 3) (LinearMap.ker A.mulVecLin) hker
  exact ⟨x, y, hx, hy, LinearMap.mem_ker.mp hmem⟩

private lemma mem_range_iff_dotProduct_eq_zero_of_finrank_sub_one
    {m : Type*} [Fintype m] (A : Matrix m m ℂ) (b : m → ℂ) (hb : b ≠ 0)
    (hrk : Fintype.card m ≤ A.rank + 1)
    (horth : ∀ x : m → ℂ, star b ⬝ᵥ (A *ᵥ x) = 0)
    (v : m → ℂ) :
    v ∈ LinearMap.range A.mulVecLin ↔ star b ⬝ᵥ v = 0 := by
  classical
  let φ : (m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ star b ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ dotProduct_add (star b) u₁ u₂
      map_smul' := fun c u ↦ dotProduct_smul c (star b) u }
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    exact horth x
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
  have hrange_phi : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun c ↦
      ⟨(c / star (b i₀)) • Pi.single i₀ 1, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_smul, dotProduct_single,
      smul_eq_mul, mul_one]
    exact div_mul_cancel₀ c (star_ne_zero.mpr hi₀)
  have hker_phi : Module.finrank ℂ (LinearMap.ker φ) + 1 = Fintype.card m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_phi, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hrn
    omega
  have hfin_le : Module.finrank ℂ (LinearMap.ker φ) ≤
      Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
    rw [← Matrix.rank]; omega
  exact SetLike.ext_iff.mp (Submodule.eq_of_le_of_finrank_le hle hfin_le) v

private lemma mem_range_iff_dotProduct_eq_zero_of_isHermitian
    {m : Type*} [Fintype m] {H : Matrix m m ℂ} (hHerm : H.IsHermitian)
    {z : m → ℂ} (hz_ne : z ≠ 0) (hz : H *ᵥ z = 0)
    (hrk : Fintype.card m ≤ H.rank + 1) (v : m → ℂ) :
    v ∈ LinearMap.range H.mulVecLin ↔ star z ⬝ᵥ v = 0 := by
  refine mem_range_iff_dotProduct_eq_zero_of_finrank_sub_one H z hz_ne hrk (fun x ↦ ?_) v
  rw [Matrix.dotProduct_mulVec]
  have hsz : star z ᵥ* H = 0 := by
    have h := congrArg star hz
    rwa [Matrix.star_mulVec, hHerm.eq, star_zero] at h
  rw [hsz, zero_dotProduct]

private lemma ne_bot_of_finrank_pos {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} (hpos : 0 < Module.finrank K S) : S ≠ ⊥ := fun h ↦ by
  rw [h, finrank_bot] at hpos
  exact Nat.not_lt_zero _ hpos

/-! ### 2. Cases `(6, ≥ 4)` and `(5, 5)` -/

private lemma isSeparableMatrix_of_finThree_rank_six
    {W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hW : IsPPT W)
    (hrk6 : W.rank = 6) (hrkPT : 3 ≤ (partialTransposeLeft W).rank)
    (hih : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  have htop : LinearMap.range W.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank, hrk6, Module.finrank_fintype_fun_eq_card]; decide)
  obtain ⟨x', y, hx', _, hmem₂⟩ := exists_prodVec_mem_of_finrank_ge (by decide : 0 < 3)
    (LinearMap.range (partialTransposeLeft W).mulVecLin) (by rwa [← Matrix.rank])
  have hx : star x' ≠ 0 := fun h0 ↦ hx' (by simpa using congrArg star h0)
  have hxy : prodVec (star x') y ≠ 0 := fun h0 ↦ by
    rcases (prodVec_eq_zero_iff (star x') y).mp h0 with h | h <;> contradiction
  exact isSeparableMatrix_of_ppt_sub_prodVec hW (star x') y hxy (by rw [htop]; trivial)
    (by simpa using hmem₂) hih

private lemma isSeparableMatrix_of_finThree_rank_five_five
    {W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hW : IsPPT W)
    (hrkW : W.rank = 5) (hrkPT : (partialTransposeLeft W).rank = 5)
    (hih : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  have hkerW : LinearMap.ker W.mulVecLin ≠ ⊥ := by
    apply ne_bot_of_finrank_pos
    have hrn := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    rw [← Matrix.rank, hrkW, Module.finrank_fintype_fun_eq_card] at hrn
    norm_num at hrn
    omega
  have hkerPT : LinearMap.ker (partialTransposeLeft W).mulVecLin ≠ ⊥ := by
    apply ne_bot_of_finrank_pos
    have hrn := LinearMap.finrank_range_add_finrank_ker (partialTransposeLeft W).mulVecLin
    rw [← Matrix.rank, hrkPT, Module.finrank_fintype_fun_eq_card] at hrn
    norm_num at hrn
    omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerW
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerPT
  let u₀ : Fin 3 → ℂ := fun j ↦ z (0, j)
  let v₀ : Fin 3 → ℂ := fun j ↦ w (0, j)
  let L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun y ↦ ![star u₀ ⬝ᵥ y, star v₀ ⬝ᵥ y]
      map_add' := fun y₁ y₂ ↦ by
        ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c y ↦ by
        ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hkerL : LinearMap.ker L ≠ ⊥ := by
    apply ne_bot_of_finrank_pos
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hle : Module.finrank ℂ (LinearMap.range L) ≤ 2 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerL
  have huy : star u₀ ⬝ᵥ y = 0 := congrFun (LinearMap.mem_ker.mp hy_mem) 0
  have hvy : star v₀ ⬝ᵥ y = 0 := congrFun (LinearMap.mem_ker.mp hy_mem) 1
  have hmem₁ : prodVec ![1, 0] y ∈ LinearMap.range W.mulVecLin := by
    rw [mem_range_iff_dotProduct_eq_zero_of_isHermitian hW.posSemidef.isHermitian hz_ne
      (LinearMap.mem_ker.mp hz_mem) (by simp [Fintype.card_prod, hrkW])]
    simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, prodVec_apply, u₀] using huy
  have hmem₂ : prodVec (star ![1, 0]) y ∈
      LinearMap.range (partialTransposeLeft W).mulVecLin := by
    rw [mem_range_iff_dotProduct_eq_zero_of_isHermitian
      hW.posSemidef_partialTransposeLeft.isHermitian hw_ne (LinearMap.mem_ker.mp hw_mem)
      (by simp [Fintype.card_prod, hrkPT])]
    simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, prodVec_apply, v₀] using hvy
  have hxy : prodVec ![1, 0] y ≠ 0 := fun h0 ↦ by
    rcases (prodVec_eq_zero_iff ![1, 0] y).mp h0 with hx | hy
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hx 0)
    · exact hy_ne hy
  exact isSeparableMatrix_of_ppt_sub_prodVec hW ![1, 0] y hxy hmem₁ hmem₂ hih

/-! ### 3. Case `(4, 5)`: adjugate structure, fixed-point root, and separability -/

private lemma prodVec_zero_one_mem_range_of_block00_one {n : ℕ}
    {W₁ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ}
    (hHerm : W₁.IsHermitian) (h00 : block00 W₁ = 1)
    {u : Fin n → ℂ} (hu : u ≠ 0)
    (hC₁ : block11 W₁ = (block01 W₁)ᴴ * block01 W₁ + vecMulVec u (star u)) :
    prodVec ![0, 1] u ∈ LinearMap.range W₁.mulVecLin := by
  have hudot : star u ⬝ᵥ u ≠ 0 := by
    have hpos := PosDef.one.dotProduct_mulVec_pos hu
    rw [one_mulVec] at hpos
    exact hpos.ne'
  let B₁ := block01 W₁
  let ξ₁ : Fin n → ℂ := (star u ⬝ᵥ u)⁻¹ • u
  let ξ₀ : Fin n → ℂ := -(B₁ *ᵥ ξ₁)
  refine ⟨fun p ↦ if p.1 = 0 then ξ₀ p.2 else ξ₁ p.2, ?_⟩
  ext ⟨i, j⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      prodVec_apply, ↓reduceIte, one_ne_zero, Fin.isValue, Matrix.cons_val_zero, zero_mul]
    have h00_sum : ∑ x : Fin n, W₁ (0, j) (0, x) * ξ₀ x = (block00 W₁ *ᵥ ξ₀) j :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← block00_apply W₁]
    have h01_sum : ∑ x : Fin n, W₁ (0, j) (1, x) * ξ₁ x = (B₁ *ᵥ ξ₁) j :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← block01_apply W₁]
    rw [h00_sum, h00, one_mulVec, h01_sum]
    simp [ξ₀]
  · simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      prodVec_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero, one_mul]
    have h10 : ∑ x : Fin n, W₁ (1, j) (0, x) * ξ₀ x = (B₁ᴴ *ᵥ ξ₀) j :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp [B₁, conjTranspose_apply, hHerm.apply (1, j) (0, x)]
    have h11 : ∑ x : Fin n, W₁ (1, j) (1, x) * ξ₁ x = (block11 W₁ *ᵥ ξ₁) j :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← block11_apply W₁]
    have hvec : vecMulVec u (star u) *ᵥ ξ₁ = u := by
      ext k
      change ∑ x : Fin n, u k * star (u x) * ((star u ⬝ᵥ u)⁻¹ * u x) = u k
      rw [show (∑ x : Fin n, u k * star (u x) * ((star u ⬝ᵥ u)⁻¹ * u x)) =
          u k * (star u ⬝ᵥ u)⁻¹ * (star u ⬝ᵥ u) by
        simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        mul_assoc, inv_mul_cancel₀ hudot, mul_one]
    have hcalc : B₁ᴴ *ᵥ ξ₀ + block11 W₁ *ᵥ ξ₁ = u := by
      rw [hC₁, add_mulVec]
      change B₁ᴴ *ᵥ (-(B₁ *ᵥ ξ₁)) + ((B₁ᴴ * B₁) *ᵥ ξ₁ + vecMulVec u (star u) *ᵥ ξ₁) = u
      rw [mulVec_neg, ← mulVec_mulVec, hvec, neg_add_cancel_left]
    rw [h10, h11]
    simpa [Pi.add_apply] using congrFun hcalc j

private lemma exists_compl_pair_finThree (a b : Fin 3) (hab : a ≠ b) :
    ∃ (c : Fin 3) (p q : Fin 2), p ≠ q ∧ c.succAbove p = a ∧ c.succAbove q = b := by
  fin_cases a <;> fin_cases b
  · exact False.elim (hab rfl)
  · exact ⟨2, 0, 1, by decide, rfl, rfl⟩
  · exact ⟨1, 0, 1, by decide, rfl, rfl⟩
  · exact ⟨2, 1, 0, by decide, rfl, rfl⟩
  · exact False.elim (hab rfl)
  · exact ⟨0, 0, 1, by decide, rfl, rfl⟩
  · exact ⟨1, 1, 0, by decide, rfl, rfl⟩
  · exact ⟨0, 1, 0, by decide, rfl, rfl⟩
  · exact False.elim (hab rfl)

private lemma rank_le_one_of_adjugate_eq_zero_finThree
    {T : Matrix (Fin 3) (Fin 3) ℂ} (hadj : T.adjugate = 0) :
    2 ≤ Module.finrank ℂ (LinearMap.ker T.mulVecLin) := by
  have hrk : T.rank ≤ 1 := by
    by_cases hT0 : T = 0
    · simp [hT0]
    obtain ⟨i₀, j₀, hTij⟩ : ∃ i₀ j₀ : Fin 3, T i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hT0 (Matrix.ext fun i j ↦ h i j)
    have hprop (i j : Fin 3) : T i₀ j₀ * T i j = T i₀ j * T i j₀ := by
      by_cases hi : i = i₀
      · subst hi; ring
      by_cases hj : j = j₀
      · subst hj; rfl
      obtain ⟨l, p, q, hpq, hlp, hlq⟩ := exists_compl_pair_finThree i₀ i (Ne.symm hi)
      obtain ⟨k, p', q', hpq', hkp, hkq⟩ := exists_compl_pair_finThree j₀ j (Ne.symm hj)
      have hdet : (T.submatrix l.succAbove k.succAbove).det = 0 := by
        have hkl := congrFun (congrFun hadj k) l
        rw [adjugate_fin_succ_eq_det_submatrix, Matrix.zero_apply, mul_eq_zero] at hkl
        exact hkl.resolve_left (pow_ne_zero _ (by norm_num))
      rw [det_fin_two] at hdet
      rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;>
        rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1) with rfl | rfl <;>
        rcases (by fin_cases p' <;> simp : p' = 0 ∨ p' = 1) with rfl | rfl <;>
        rcases (by fin_cases q' <;> simp : q' = 0 ∨ q' = 1) with rfl | rfl
      all_goals first
        | exact False.elim (hpq rfl)
        | exact False.elim (hpq' rfl)
        | (simp only [Matrix.submatrix_apply] at hdet; rw [← hlp, ← hlq, ← hkp, ← hkq];
           first | linear_combination hdet | linear_combination -hdet)
    have hsub : LinearMap.range T.mulVecLin ≤ Submodule.span ℂ {fun i ↦ T i j₀} := by
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨(T *ᵥ x) i₀ / T i₀ j₀, funext fun i ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mulVecLin_apply, mulVec, dotProduct]
      rw [div_mul_eq_mul_div, div_eq_iff hTij]
      calc (∑ j : Fin 3, T i₀ j * x j) * T i j₀
          = ∑ j : Fin 3, (T i₀ j * T i j₀) * x j := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin 3, (T i₀ j₀ * T i j) * x j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hprop i j]
        _ = (∑ j : Fin 3, T i j * x j) * T i₀ j₀ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcard : ({fun i ↦ T i j₀} : Set (Fin 3 → ℂ)).toFinset.card = 1 := by simp
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans hcard.le)
  have hrn := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank] at hrn
  omega

private lemma rank_ge_two_of_adjugate_ne_zero_finThree
    {T : Matrix (Fin 3) (Fin 3) ℂ} {k₀ j₀ : Fin 3} (hkj : T.adjugate k₀ j₀ ≠ 0) :
    2 ≤ T.rank := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := T.submatrix j₀.succAbove k₀.succAbove
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hkj
    rw [adjugate_fin_succ_eq_det_submatrix]
    change (-1 : ℂ) ^ (j₀ + k₀ : ℕ) * M.det = 0
    simp [h0]
  have hM_inj : Function.Injective M.mulVecLin := fun w₁ w₂ hw ↦ by
    have h0 : M *ᵥ (w₁ - w₂) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.mpr hw
    by_contra hne
    have hdet0 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w₁ - w₂, sub_ne_zero.mpr hne, h0⟩
    exact hM_det hdet0
  let S : Matrix (Fin 3) (Fin 2) ℂ := T.submatrix id k₀.succAbove
  let π : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v i ↦ v (j₀.succAbove i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : π.comp S.mulVecLin = M.mulVecLin := by
    ext w i
    simp [π, S, M, mulVec, dotProduct]
  have hS_inj : Function.Injective S.mulVecLin := fun w₁ w₂ hw ↦
    hM_inj (by rw [← hcomp]; exact congrArg π hw)
  have hS_le : LinearMap.range S.mulVecLin ≤ LinearMap.range T.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    refine ⟨∑ a : Fin 2, w a • Pi.single (k₀.succAbove a) 1, funext fun i ↦ ?_⟩
    simp only [mulVecLin_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero, S, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  have hrkS : Module.finrank ℂ (LinearMap.range S.mulVecLin) = 2 := by
    rw [LinearMap.finrank_range_of_inj hS_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [Matrix.rank]
  exact hrkS ▸ Submodule.finrank_mono hS_le

private lemma adjugate_smul_one_sub (A : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A).adjugate =
      lam ^ 2 • 1 + lam • (A - A.trace • 1) + A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, Matrix.trace, Fin.sum_univ_three] <;> ring

private lemma real_cubic_unit_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t ^ 2) ≤ 3 / 4 := by
  have h1 : 0 ≤ (t - 1 / 2) ^ 2 * (t + 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (2 - t) / 4 := by linarith
  linarith

private lemma exists_root_cubic_fixedPoint
    (c₀ a₂ a₁ a₀ b₂ b₁ : ℂ) (hc₀ : c₀ ≠ 0) :
    ∃ lam : ℂ,
      star c₀ * ((‖lam‖ ^ 2 : ℝ) : ℂ) * lam +
        (lam ^ 2 * a₂ + lam * a₁ + a₀ + star lam * lam * b₂ + star lam * b₁) = 0 := by
  let q : ℂ → ℂ := fun lam ↦
    lam ^ 2 * a₂ + lam * a₁ + a₀ + star lam * lam * b₂ + star lam * b₁
  let M₀ : ℝ := ‖a₂‖ + ‖b₂‖ + ‖a₁‖ + ‖b₁‖ + ‖a₀‖
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let R : ℝ := max 1 (4 * M₀ / ‖c₀‖)
  have hR_one : 1 ≤ R := le_max_left 1 _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have hM₀_le : M₀ / ‖c₀‖ ≤ R / 4 := by
    have h4 : 4 * M₀ / ‖c₀‖ ≤ R := le_max_right 1 _
    rw [mul_div_assoc] at h4
    linarith
  let denom : ℂ := star c₀ * ((R ^ 2 : ℝ) : ℂ)
  have hdenom_ne : denom ≠ 0 := by
    refine mul_ne_zero (star_ne_zero.mpr hc₀) ?_
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hR_pos.ne')
  have hdenom_norm : ‖denom‖ = ‖c₀‖ * R ^ 2 := by
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg R)]
  let h : ℂ → ℂ := fun lam ↦
    star c₀ * ((‖lam‖ ^ 2 : ℝ) : ℂ) * lam + q lam
  let f : ℂ → ℂ := fun lam ↦ lam - h lam / denom
  have hf_cont : Continuous f := by
    unfold f h q
    fun_prop
  have hf_maps : ∀ lam ∈ Metric.closedBall (0 : ℂ) R, f lam ∈ Metric.closedBall (0 : ℂ) R := by
    intro lam hlam
    rw [Metric.mem_closedBall, dist_zero_right] at hlam ⊢
    have hlam_nn : 0 ≤ ‖lam‖ := norm_nonneg lam
    have hf_split : f lam =
        ((1 - ‖lam‖ ^ 2 / R ^ 2 : ℝ) : ℂ) * lam - q lam / denom := by
      have hR2 : ((R ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hR_pos.ne')
      have hsc_ne : star c₀ ≠ 0 := star_ne_zero.mpr hc₀
      dsimp only [f, h, denom]
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
      field_simp [hR2, hsc_ne]
      ring
    have hcoeff_nn : 0 ≤ 1 - ‖lam‖ ^ 2 / R ^ 2 := by
      rw [sub_nonneg, div_le_one (pow_pos hR_pos 2)]
      exact pow_le_pow_left₀ hlam_nn hlam 2
    have h1_bound : ‖((1 - ‖lam‖ ^ 2 / R ^ 2 : ℝ) : ℂ) * lam‖ ≤ (3 / 4) * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
      let t : ℝ := ‖lam‖ / R
      have ht0 : 0 ≤ t := div_nonneg hlam_nn hR_pos.le
      have ht1 : t ≤ 1 := (div_le_one hR_pos).mpr hlam
      have hident : (1 - ‖lam‖ ^ 2 / R ^ 2) * ‖lam‖ = R * (t * (1 - t ^ 2)) := by
        dsimp only [t]; field_simp [hR_pos.ne']
      rw [hident]
      exact (mul_le_mul_of_nonneg_left (real_cubic_unit_bound ht0 ht1) hR_pos.le).trans_eq
        (by ring)
    have hq_bound : ‖q lam‖ ≤ M₀ * R ^ 2 := by
      have hlam_R2 : ‖lam‖ ≤ R ^ 2 := hlam.trans (by nlinarith)
      have hlam2_R2 : ‖lam‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hlam_nn hlam 2
      have h1_R2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      calc ‖q lam‖
          = ‖lam ^ 2 * a₂ + lam * a₁ + a₀ + star lam * lam * b₂ + star lam * b₁‖ := rfl
        _ ≤ ‖lam ^ 2 * a₂ + lam * a₁ + a₀ + star lam * lam * b₂‖ + ‖star lam * b₁‖ :=
            norm_add_le _ _
        _ ≤ ‖lam ^ 2 * a₂ + lam * a₁ + a₀‖ + ‖star lam * lam * b₂‖ + ‖star lam * b₁‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖lam ^ 2 * a₂ + lam * a₁‖ + ‖a₀‖ + ‖star lam * lam * b₂‖ + ‖star lam * b₁‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖lam ^ 2 * a₂‖ + ‖lam * a₁‖ + ‖a₀‖ + ‖star lam * lam * b₂‖ + ‖star lam * b₁‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖lam‖ ^ 2 * ‖a₂‖ + ‖lam‖ * ‖a₁‖ + ‖a₀‖ + ‖lam‖ ^ 2 * ‖b₂‖ + ‖lam‖ * ‖b₁‖ := by
            simp only [norm_mul, norm_pow, norm_star, ← sq]
        _ ≤ R ^ 2 * ‖a₂‖ + R ^ 2 * ‖a₁‖ + R ^ 2 * ‖a₀‖ + R ^ 2 * ‖b₂‖ + R ^ 2 * ‖b₁‖ := by
            have ha0 : ‖a₀‖ ≤ R ^ 2 * ‖a₀‖ := le_mul_of_one_le_left (norm_nonneg a₀) h1_R2
            gcongr
        _ = M₀ * R ^ 2 := by dsimp only [M₀]; ring
    have h2_bound : ‖q lam / denom‖ ≤ R / 4 := by
      rw [norm_div, hdenom_norm]
      have hden_pos : 0 < ‖c₀‖ * R ^ 2 := mul_pos hc₀_pos (pow_pos hR_pos 2)
      calc ‖q lam‖ / (‖c₀‖ * R ^ 2)
          ≤ (M₀ * R ^ 2) / (‖c₀‖ * R ^ 2) := div_le_div_of_nonneg_right hq_bound hden_pos.le
        _ = M₀ / ‖c₀‖ := by field_simp [hR_pos.ne']
        _ ≤ R / 4 := hM₀_le
    calc ‖f lam‖
        = ‖((1 - ‖lam‖ ^ 2 / R ^ 2 : ℝ) : ℂ) * lam - q lam / denom‖ := by rw [hf_split]
      _ ≤ ‖((1 - ‖lam‖ ^ 2 / R ^ 2 : ℝ) : ℂ) * lam‖ + ‖q lam / denom‖ := norm_sub_le _ _
      _ ≤ (3 / 4) * R + R / 4 := add_le_add h1_bound h2_bound
      _ = R := by ring
  let F : C(Metric.closedBall (0 : ℂ) R, Metric.closedBall (0 : ℂ) R) :=
    ⟨fun x ↦ ⟨f x.1, hf_maps x.1 x.2⟩,
      (hf_cont.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨lam, hfix⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : ℂ) hR_pos.le F
  refine ⟨lam.1, ?_⟩
  have hfeq : f lam.1 = lam.1 := congrArg Subtype.val hfix
  have hdiv0 : h lam.1 / denom = 0 := by
    calc h lam.1 / denom = lam.1 - (lam.1 - h lam.1 / denom) := by ring
      _ = lam.1 - f lam.1 := rfl
      _ = 0 := by rw [hfeq, sub_self]
  exact (div_eq_zero_iff.mp hdiv0).resolve_right hdenom_ne

private lemma isSeparableMatrix_of_rank_four_five_candidate
    {W₁ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (hW₁ : IsPPT W₁) (h00₁ : block00 W₁ = 1)
    (hrkPT₁ : (partialTransposeLeft W₁).rank = 5)
    {u₁ w : Fin 3 → ℂ} {wFull : Fin 2 × Fin 3 → ℂ}
    (hu₁ : u₁ ≠ 0)
    (hC₁ : block11 W₁ = (block01 W₁)ᴴ * block01 W₁ + vecMulVec u₁ (star u₁))
    (hw_ne : wFull ≠ 0) (hw_ker : partialTransposeLeft W₁ *ᵥ wFull = 0)
    (hv₀ : ∀ j, w j = wFull (0, j)) {v₁ : Fin 3 → ℂ} (hv₁ : ∀ j, v₁ j = wFull (1, j))
    (lam : ℂ) (y : Fin 3 → ℂ) (hy : y ≠ 0)
    (hc : ∃ c : ℂ, (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (block01 W₁)ᴴ) *ᵥ y = c • u₁)
    (hperp : star y ⬝ᵥ (w + lam • v₁) = 0)
    (hih₁ : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W₁ → W'.IsSeparableMatrix) :
    W₁.IsSeparableMatrix := by
  rcases hc with ⟨c, hc⟩
  have hy_eq : (block01 W₁)ᴴ *ᵥ y = lam • y - c • u₁ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hc
    ext j
    have hj := congrFun hc j
    dsimp at hj ⊢
    linear_combination -hj
  have hmem₁ :=
    prodVec_mem_range_of_block00_one hW₁.posSemidef.isHermitian h00₁ hu₁ hC₁ hy_eq
  have hmem₂ : prodVec (star ![1, lam]) y ∈
      LinearMap.range (partialTransposeLeft W₁).mulVecLin := by
    rw [mem_range_iff_dotProduct_eq_zero_of_isHermitian
      hW₁.posSemidef_partialTransposeLeft.isHermitian hw_ne hw_ker
      (by simp [Fintype.card_prod, hrkPT₁])]
    have hdot : star wFull ⬝ᵥ prodVec (star ![1, lam]) y =
        star (star y ⬝ᵥ (w + lam • v₁)) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, prodVec_apply, Pi.star_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, star_add, star_star, hv₀,
        hv₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul, add_mul,
        Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hdot, hperp, star_zero]
  have hxy : prodVec ![1, lam] y ≠ 0 := fun h0 ↦ by
    rcases (prodVec_eq_zero_iff ![1, lam] y).mp h0 with hx | hy0
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hx 0)
    · exact hy hy0
  exact isSeparableMatrix_of_ppt_sub_prodVec hW₁ ![1, lam] y hxy hmem₁ hmem₂ hih₁

private lemma isSeparableMatrix_of_finThree_rank_four_five
    {W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hW : IsPPT W)
    (hrkW : W.rank = 4) (hrkPT : (partialTransposeLeft W).rank = 5)
    (hih : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  by_cases hker0 : ∃ y : Fin 3 → ℂ, y ≠ 0 ∧ W *ᵥ prodVec (Pi.single 0 1) y = 0
  · obtain ⟨y, hy, hWy⟩ := hker0
    exact isSeparableMatrix_of_prodVec_mem_ker_two isSeparableMatrix_of_isPPT_finTwo_finTwo
      hW (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0)) hy hWy
  push Not at hker0
  obtain ⟨W₁, hW₁, hsep₁, hrk₁, hrkPT₁, h00₁⟩ :=
    exists_schur_normalized_of_block00_posDef hW
      (block00_posDef_of_no_prodVec_ker hW.posSemidef hker0)
  have hsum₁ : pptRankSum W₁ = pptRankSum W := by simp [pptRankSum_def, hrk₁, hrkPT₁]
  have hih₁ : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W₁ → W'.IsSeparableMatrix :=
    fun W' hW' hlt ↦ hih W' hW' (hsum₁ ▸ hlt)
  have hrkW₁ : W₁.rank = 4 := hrk₁.trans hrkW
  have hrkPT₁' : (partialTransposeLeft W₁).rank = 5 := hrkPT₁.trans hrkPT
  have hsc := schur_complement_of_block00_one hW₁.posSemidef.isHermitian h00₁
  obtain ⟨hD₁_psd, hD₁_rk⟩ := hsc.1 hW₁.posSemidef
  obtain ⟨u₁, hu₁_ne, hD₁_eq⟩ := exists_rankOne_vecMulVec_of_posSemidef_rank_one hD₁_psd (by omega)
  let B₁ := block01 W₁
  have hC₁ : block11 W₁ = B₁ᴴ * B₁ + vecMulVec u₁ (star u₁) := by
    rw [← hD₁_eq]; simp [B₁]
  have hkerPT : LinearMap.ker (partialTransposeLeft W₁).mulVecLin ≠ ⊥ := by
    apply ne_bot_of_finrank_pos
    have hrn := LinearMap.finrank_range_add_finrank_ker (partialTransposeLeft W₁).mulVecLin
    rw [← Matrix.rank, hrkPT₁', Module.finrank_fintype_fun_eq_card] at hrn
    norm_num at hrn
    omega
  obtain ⟨wFull, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerPT
  have hw_ker : partialTransposeLeft W₁ *ᵥ wFull = 0 := LinearMap.mem_ker.mp hw_mem
  let v₀ : Fin 3 → ℂ := fun j ↦ wFull (0, j)
  let v₁ : Fin 3 → ℂ := fun j ↦ wFull (1, j)
  refine hsep₁.mp ?_
  by_cases hc₀ : star u₁ ⬝ᵥ v₁ = 0
  · have hmem₁ := prodVec_zero_one_mem_range_of_block00_one hW₁.posSemidef.isHermitian h00₁
      hu₁_ne hC₁
    have hmem₂ : prodVec (star ![0, 1]) u₁ ∈
        LinearMap.range (partialTransposeLeft W₁).mulVecLin := by
      rw [mem_range_iff_dotProduct_eq_zero_of_isHermitian
        hW₁.posSemidef_partialTransposeLeft.isHermitian hw_ne hw_ker
        (by simp [Fintype.card_prod, hrkPT₁'])]
      have hv₁u₁ : star v₁ ⬝ᵥ u₁ = 0 := by
        have hst : star (star u₁ ⬝ᵥ v₁) = star v₁ ⬝ᵥ u₁ := by
          simp [dotProduct, star_sum, star_mul, mul_comm]
        rw [← hst, hc₀, star_zero]
      simpa [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, prodVec_apply, v₁] using hv₁u₁
    have hxy : prodVec ![0, 1] u₁ ≠ 0 := fun h0 ↦ by
      rcases (prodVec_eq_zero_iff ![0, 1] u₁).mp h0 with hx | hu
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun hx 1)
      · exact hu₁_ne hu
    exact isSeparableMatrix_of_ppt_sub_prodVec hW₁ ![0, 1] u₁ hxy hmem₁ hmem₂ hih₁
  let yPoly : ℂ → (Fin 3 → ℂ) := fun lam ↦
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₁ᴴ).adjugate *ᵥ u₁
  by_cases hroot : ∃ lam₀ : ℂ, yPoly lam₀ = 0
  · obtain ⟨lam₀, hlam₀⟩ := hroot
    let T : Matrix (Fin 3) (Fin 3) ℂ := lam₀ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₁ᴴ
    let q : Fin 3 → ℂ := v₀ + lam₀ • v₁
    have hTdet : T.det = 0 := by
      have hmul : T *ᵥ yPoly lam₀ = T.det • u₁ := by
        change T *ᵥ (T.adjugate *ᵥ u₁) = T.det • u₁
        rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
      rw [hlam₀, mulVec_zero] at hmul
      exact (smul_eq_zero.mp hmul.symm).resolve_right hu₁_ne
    by_cases hadj : T.adjugate = 0
    · have hker_T : 2 ≤ Module.finrank ℂ (LinearMap.ker T.mulVecLin) :=
        rank_le_one_of_adjugate_eq_zero_finThree hadj
      let ψ : LinearMap.ker T.mulVecLin →ₗ[ℂ] ℂ :=
        { toFun := fun v ↦ star q ⬝ᵥ v.1
          map_add' := fun v₁ v₂ ↦ dotProduct_add (star q) v₁.1 v₂.1
          map_smul' := fun c v ↦ dotProduct_smul c (star q) v.1 }
      have hker_psi : LinearMap.ker ψ ≠ ⊥ := by
        apply ne_bot_of_finrank_pos
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ
        have hle : Module.finrank ℂ (LinearMap.range ψ) ≤ 1 := by
          simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ)
        omega
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_psi
      have hy_val : y.1 ≠ 0 := fun h0 ↦ hy_ne (Subtype.ext h0)
      have hTy : T *ᵥ y.1 = 0 := LinearMap.mem_ker.mp y.2
      have hqy : star q ⬝ᵥ y.1 = 0 := LinearMap.mem_ker.mp hy_mem
      have hyq : star y.1 ⬝ᵥ q = 0 := by
        have hst : star (star q ⬝ᵥ y.1) = star y.1 ⬝ᵥ q := by
          simp [dotProduct, star_sum, star_mul, mul_comm]
        rw [← hst, hqy, star_zero]
      exact isSeparableMatrix_of_rank_four_five_candidate hW₁ h00₁ hrkPT₁' hu₁_ne hC₁
        hw_ne hw_ker (fun _ ↦ rfl) (fun _ ↦ rfl) lam₀ y.1 hy_val ⟨0, by simpa [T] using hTy⟩
        hyq hih₁
    · obtain ⟨k₀, j₀, hkj⟩ : ∃ k₀ j₀ : Fin 3, T.adjugate k₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hadj (Matrix.ext fun k j ↦ h k j)
      have hrkT_ge : 2 ≤ T.rank := rank_ge_two_of_adjugate_ne_zero_finThree hkj
      obtain ⟨z₁, hz₁_ne, hz₁_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hTdet
      have hrn := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank] at hrn
      have hrkT_eq : T.rank = 2 := by
        have hk_ne : LinearMap.ker T.mulVecLin ≠ ⊥ := fun hbot ↦ hz₁_ne <| by
          have hm : z₁ ∈ (⊥ : Submodule ℂ (Fin 3 → ℂ)) := hbot ▸ LinearMap.mem_ker.mpr hz₁_ker
          simpa using hm
        have hk1 : 0 < Module.finrank ℂ (LinearMap.ker T.mulVecLin) :=
          Nat.pos_of_ne_zero fun h0 ↦ hk_ne (Submodule.finrank_eq_zero.mp h0)
        omega
      by_cases hz₁q : star z₁ ⬝ᵥ q = 0
      · exact isSeparableMatrix_of_rank_four_five_candidate hW₁ h00₁ hrkPT₁' hu₁_ne hC₁
          hw_ne hw_ker (fun _ ↦ rfl) (fun _ ↦ rfl) lam₀ z₁ hz₁_ne
          ⟨0, by simpa [T] using hz₁_ker⟩ hz₁q hih₁
      let b : Fin 3 → ℂ := fun i ↦ star (T.adjugate k₀ i)
      have hb_ne : b ≠ 0 := fun h0 ↦ hkj (star_eq_zero.mp (congrFun h0 j₀))
      have hu₁_range : u₁ ∈ LinearMap.range T.mulVecLin := by
        rw [mem_range_iff_dotProduct_eq_zero_of_finrank_sub_one T b hb_ne
          (by simp [hrkT_eq]) (fun x ↦ ?_)]
        · have hdot : star b ⬝ᵥ u₁ = yPoly lam₀ k₀ := by
            simp [b, yPoly, T, mulVec, dotProduct]
          rw [hdot, hlam₀, Pi.zero_apply]
        · have hsb : star b = T.adjugate k₀ := funext fun i ↦ star_star _
          have hdot : star b ⬝ᵥ (T *ᵥ x) = ((T.adjugate * T) *ᵥ x) k₀ := by
            rw [hsb]
            change (T.adjugate *ᵥ (T *ᵥ x)) k₀ = ((T.adjugate * T) *ᵥ x) k₀
            rw [mulVec_mulVec]
          rw [hdot, adjugate_mul, hTdet, zero_smul, zero_mulVec, Pi.zero_apply]
      obtain ⟨z₀, hz₀⟩ := hu₁_range
      rw [mulVecLin_apply] at hz₀
      let t : ℂ := star (-(star z₀ ⬝ᵥ q) / (star z₁ ⬝ᵥ q))
      let y : Fin 3 → ℂ := z₀ + t • z₁
      have hTy : T *ᵥ y = u₁ := by
        dsimp only [y]
        rw [mulVec_add, mulVec_smul, hz₀, hz₁_ker, smul_zero, add_zero]
      have hy_ne : y ≠ 0 := fun h0 ↦ by
        rw [h0, mulVec_zero] at hTy
        exact hu₁_ne hTy.symm
      have hyq : star y ⬝ᵥ q = 0 := by
        have hst : star t = -(star z₀ ⬝ᵥ q) / (star z₁ ⬝ᵥ q) := star_star _
        simp only [y, star_add, star_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hst]
        rw [div_mul_cancel₀ _ hz₁q, add_neg_cancel]
      exact isSeparableMatrix_of_rank_four_five_candidate hW₁ h00₁ hrkPT₁' hu₁_ne hC₁
        hw_ne hw_ker (fun _ ↦ rfl) (fun _ ↦ rfl) lam₀ y hy_ne ⟨1, by simpa [T] using hTy⟩
        hyq hih₁
  push Not at hroot
  let A : Matrix (Fin 3) (Fin 3) ℂ := B₁ᴴ
  let y₁ : Fin 3 → ℂ := (A - A.trace • 1) *ᵥ u₁
  let y₀ : Fin 3 → ℂ := A.adjugate *ᵥ u₁
  have hyPoly_exp (lam : ℂ) : yPoly lam = lam ^ 2 • u₁ + lam • y₁ + y₀ := by
    dsimp only [yPoly, A, y₁, y₀]
    rw [adjugate_smul_one_sub A lam, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  let a₂ : ℂ := star v₀ ⬝ᵥ u₁
  let a₁ : ℂ := star v₀ ⬝ᵥ y₁
  let a₀ : ℂ := star v₀ ⬝ᵥ y₀
  let b₂ : ℂ := star v₁ ⬝ᵥ y₁
  let b₁ : ℂ := star v₁ ⬝ᵥ y₀
  obtain ⟨lam, hlam_eq⟩ := exists_root_cubic_fixedPoint (star u₁ ⬝ᵥ v₁) a₂ a₁ a₀ b₂ b₁ hc₀
  have hg_zero : star (yPoly lam) ⬝ᵥ (v₀ + lam • v₁) = 0 := by
    have hconj : star (star (yPoly lam) ⬝ᵥ (v₀ + lam • v₁)) =
        star (v₀ + lam • v₁) ⬝ᵥ yPoly lam := by
      simp [dotProduct, star_sum, star_mul, mul_comm]
    have hexp : star (v₀ + lam • v₁) ⬝ᵥ yPoly lam =
        star (star u₁ ⬝ᵥ v₁) * ((‖lam‖ ^ 2 : ℝ) : ℂ) * lam +
          (lam ^ 2 * a₂ + lam * a₁ + a₀ + star lam * lam * b₂ + star lam * b₁) := by
      rw [hyPoly_exp lam]
      simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      have hv₁u₁ : star v₁ ⬝ᵥ u₁ = star (star u₁ ⬝ᵥ v₁) := by
        simp [dotProduct, star_sum, star_mul, mul_comm]
      have hlam_sq : star lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      dsimp only [a₂, a₁, a₀, b₂, b₁]
      rw [hv₁u₁]
      linear_combination (star (star u₁ ⬝ᵥ v₁)) * lam * hlam_sq
    rw [← star_eq_zero, hconj, hexp]
    exact hlam_eq
  have hdet_mul : (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₁ᴴ) *ᵥ yPoly lam =
      (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B₁ᴴ).det • u₁ := by
    change (lam • 1 - B₁ᴴ) *ᵥ ((lam • 1 - B₁ᴴ).adjugate *ᵥ u₁) = _
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  exact isSeparableMatrix_of_rank_four_five_candidate hW₁ h00₁ hrkPT₁' hu₁_ne hC₁
    hw_ne hw_ker (fun _ ↦ rfl) (fun _ ↦ rfl) lam (yPoly lam) (hroot lam)
    ⟨_, hdet_mul⟩ hg_zero hih₁

/-! ### 4. Main theorem -/

/-- **Rank-Five PPT Separability on `Fin 2 × Fin 3`**: if `W` is PPT on `Fin 2 × Fin 3` with
`9 ≤ pptRankSum W` and every PPT matrix of strictly smaller `pptRankSum` is separable, then `W`
is separable. -/
theorem isSeparableMatrix_of_isPPT_finTwo_finThree_rank_ge_five
    (W : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (hW : IsPPT W)
    (hrank : 9 ≤ pptRankSum W)
    (ih : ∀ W' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ,
      IsPPT W' → pptRankSum W' < pptRankSum W → W'.IsSeparableMatrix) :
    W.IsSeparableMatrix := by
  have hleW := rank_finTwo_finThree_le W
  have hlePT := rank_finTwo_finThree_le (partialTransposeLeft W)
  by_cases hrkW3 : W.rank ≤ 3
  · obtain ⟨x, y, hx, hy, hker⟩ := prodVec_mem_ker_of_finThree_rank_le_three hrkW3
    exact isSeparableMatrix_of_prodVec_mem_ker_two
      isSeparableMatrix_of_isPPT_finTwo_finTwo hW hx hy hker
  by_cases hrkPT3 : (partialTransposeLeft W).rank ≤ 3
  · obtain ⟨x, y, hx, hy, hker⟩ := prodVec_mem_ker_of_finThree_rank_le_three hrkPT3
    exact isSeparableMatrix_of_prodVec_mem_ker_partialTransposeLeft_two
      isSeparableMatrix_of_isPPT_finTwo_finTwo hW hx hy hker
  by_cases hrkW6 : W.rank = 6
  · exact isSeparableMatrix_of_finThree_rank_six hW hrkW6 (by omega) ih
  by_cases hrkPT6 : (partialTransposeLeft W).rank = 6
  · exact isSeparableMatrix_partialTransposeLeft_iff.mp
      (isSeparableMatrix_of_finThree_rank_six hW.partialTransposeLeft hrkPT6
        (by simpa using (by omega : 3 ≤ W.rank))
        fun W' hW' hlt ↦ ih W' hW' (by simpa using hlt))
  have hsum := pptRankSum_def W
  by_cases h55 : W.rank = 5 ∧ (partialTransposeLeft W).rank = 5
  · exact isSeparableMatrix_of_finThree_rank_five_five hW h55.1 h55.2 ih
  by_cases h45 : W.rank = 4 ∧ (partialTransposeLeft W).rank = 5
  · exact isSeparableMatrix_of_finThree_rank_four_five hW h45.1 h45.2 ih
  have h54 : W.rank = 5 ∧ (partialTransposeLeft W).rank = 4 := by omega
  exact isSeparableMatrix_partialTransposeLeft_iff.mp
    (isSeparableMatrix_of_finThree_rank_four_five hW.partialTransposeLeft h54.2
      (by simpa using h54.1) fun W' hW' hlt ↦ ih W' hW' (by simpa using hlt))

end Matrix
