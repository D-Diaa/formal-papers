module

public import PaperLib.RingTheory.LaurentSeries.MeromorphicConnection

/-!
# Fuchs' Valuation Criterion and Rank-2 Nilpotent Residue Obstructions

Formal valuation criterion of Fuchs for higher-order scalar linear differential operators over
`ℂ((z))` and cyclic-vector residue obstructions for regular-singular connections:

1. **Row-companion connections**: `companionMatrix a` and its equivalence with the `r`-th order
   scalar differential equation `y^{(r)} + ∑ k, a_k y^{(r - 1 - k)} = 0`
   (`nabla_companionMatrix_eq_zero_iff`).
2. **Fuchs' valuation criterion**: `fuchs_criterion`, `fuchs_criterion_converse`, and
   `fuchs_criterion_iff`, characterizing formal regular singularity of `companionMatrix a` by the
   pole-order bounds `PoleOrderLe (k + 1) (a k)`.
3. **Cyclic-vector obstructions in rank 2**: `mat2`, `companion2_gauge_eq`,
   `companion2_obstruction`, and `nilpotent2_obstruction`.

## Main declarations

- `LaurentSeries.companionMatrix`, `LaurentSeries.nabla_companionMatrix_eq_zero_iff`
- `LaurentSeries.fuchs_criterion`, `LaurentSeries.fuchs_criterion_converse`,
  `LaurentSeries.fuchs_criterion_iff`
- `LaurentSeries.mat2`, `LaurentSeries.companion2_gauge_eq`,
  `LaurentSeries.companion2_obstruction`, `LaurentSeries.nilpotent2_obstruction`

## Source correspondence

* C. Sabbah, *Isomonodromic Deformations and Frobenius Manifolds*, Springer, 2007
  (`\label{thm:mh-fuchs-iff}`, `\label{thm:mh-fuchs-nilpotent2}`).
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries Matrix

namespace LaurentSeries

noncomputable section

private lemma derivative_one_eq_zero : LaurentSeries.derivative ℂ (1 : ℂ⸨X⸩) = 0 := by
  ext n; rw [LaurentSeries.coeff_derivative, HahnSeries.coeff_one]
  split_ifs with h
  · rw [show n = -1 by omega]; norm_num
  · simp

private lemma hasseDeriv_one_eq_zero : hasseDeriv ℂ 1 (1 : ℂ⸨X⸩) = 0 := derivative_one_eq_zero

/-- Row-companion connection matrix for `y^{(r)} + ∑ k, a_k y^{(r - 1 - k)} = 0`. -/
def companionMatrix {r : ℕ} (a : Fin r → ℂ⸨X⸩) : Matrix (Fin r) (Fin r) ℂ⸨X⸩ :=
  Matrix.of fun i j ↦
    if i.1 + 1 < r then (if i.1 + 1 = j.1 then -1 else 0) else a ⟨r - 1 - j.1, by omega⟩

theorem nabla_companionMatrix_eq_zero_iff {r : ℕ} (hr : 0 < r) (a : Fin r → ℂ⸨X⸩) (y : ℂ⸨X⸩) :
    nabla (companionMatrix a) (fun i ↦ (LaurentSeries.derivative ℂ)^[i.1] y) = 0 ↔
      (LaurentSeries.derivative ℂ)^[r] y +
        ∑ k : Fin r, a k * (LaurentSeries.derivative ℂ)^[r - 1 - k.1] y = 0 := by
  let v : Fin r → ℂ⸨X⸩ := fun i ↦ (LaurentSeries.derivative ℂ)^[i.1] y
  have hrow_lt : ∀ i : Fin r, i.1 + 1 < r → nabla (companionMatrix a) v i = 0 := fun i hi ↦ by
    rw [nabla_apply, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
    · simp only [companionMatrix, Matrix.of_apply, ite_eq_left hi, ↓reduceIte, neg_one_mul, v]
      rw [← Function.iterate_succ_apply' (LaurentSeries.derivative ℂ) i.1 y]; ring
    · intro j _ hj; have hne : i.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [companionMatrix, hi, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hrow_last : nabla (companionMatrix a) v ⟨r - 1, by omega⟩ =
      (LaurentSeries.derivative ℂ)^[r] y +
        ∑ k : Fin r, a k * (LaurentSeries.derivative ℂ)^[r - 1 - k.1] y := by
    rw [nabla_apply]
    have hder : LaurentSeries.derivative ℂ (v ⟨r - 1, by omega⟩) =
        (LaurentSeries.derivative ℂ)^[r] y := by
      simp only [v, ← Function.iterate_succ_apply' (LaurentSeries.derivative ℂ) (r - 1) y]
      congr 1; omega
    rw [hder]; congr 1
    refine Finset.sum_nbij' (fun j : Fin r ↦ (⟨r - 1 - j.1, by omega⟩ : Fin r))
      (fun k : Fin r ↦ (⟨r - 1 - k.1, by omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ by ext; dsimp; omega) (fun _ _ ↦ by ext; dsimp; omega) fun j _ ↦ by
        simp only [companionMatrix, Matrix.of_apply, v, show ¬ ((r - 1) + 1 < r) by omega,
          ↓reduceIte]; congr 2; omega
  constructor
  · intro h; have h' := congrFun h ⟨r - 1, by omega⟩; rwa [hrow_last] at h'
  · intro h; refine funext fun i ↦ ?_; by_cases hi : i.1 + 1 < r
    · exact hrow_lt i hi
    · have hi_lt : i.1 < r := i.isLt
      have heq : i = ⟨r - 1, by omega⟩ := Fin.ext (show i.1 = r - 1 by omega)
      change nabla (companionMatrix a) v i = 0; rw [heq, hrow_last, h]

private def rowOp {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (w : Fin r → ℂ⸨X⸩) :
    Fin r → ℂ⸨X⸩ := vecDeriv w - w ᵥ* M

private def thetaOp {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (w : Fin r → ℂ⸨X⸩) :
    Fin r → ℂ⸨X⸩ := single (1 : ℤ) (1 : ℂ) • vecDeriv w - w ᵥ* A

private lemma thetaOp_add {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (u v : Fin r → ℂ⸨X⸩) :
    thetaOp A (u + v) = thetaOp A u + thetaOp A v := funext fun i ↦ by
  simp only [thetaOp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    Matrix.add_vecMul]; ring

private lemma thetaOp_smul_complex {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (c : ℂ) (u : Fin r → ℂ⸨X⸩) : thetaOp A (c • u) = c • thetaOp A u := funext fun i ↦ by
  simp only [thetaOp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_smul, Matrix.smul_vecMul,
    smul_sub]; rw [mul_smul_comm]

private lemma thetaOp_smul_laurent {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (f : ℂ⸨X⸩) (u : Fin r → ℂ⸨X⸩) :
    thetaOp A (f • u) = (single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f) • u +
      f • thetaOp A u := funext fun i ↦ by
  simp only [thetaOp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecDeriv_smul,
    vecDeriv_apply, Matrix.vecMul, dotProduct]
  rw [show ∑ j : Fin r, (f * u j) * A j i = f * ∑ j : Fin r, u j * A j i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]; ring

private lemma thetaOp_single_one_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (u : Fin r → ℂ⸨X⸩) :
    thetaOp A (single (1 : ℤ) (1 : ℂ) • u) = single (1 : ℤ) (1 : ℂ) • (u + thetaOp A u) := by
  rw [thetaOp_smul_laurent, show single (1 : ℤ) (1 : ℂ) *
    LaurentSeries.derivative ℂ (single (1 : ℤ) (1 : ℂ)) = single (1 : ℤ) (1 : ℂ) by
      simp [LaurentSeries.derivative_apply], smul_add]

private lemma thetaOp_single_smul {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ⸨X⸩)
    (k : ℕ) (w : Fin r → ℂ⸨X⸩) :
    thetaOp (single (1 : ℤ) (1 : ℂ) • M) (single (k : ℤ) (1 : ℂ) • w) =
      (k : ℂ) • (single (k : ℤ) (1 : ℂ) • w) + single ((k : ℤ) + 1) (1 : ℂ) • rowOp M w := by
  rw [thetaOp_smul_laurent]
  have hderiv : single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ (single (k : ℤ) (1 : ℂ)) =
      (k : ℂ) • single (k : ℤ) (1 : ℂ) := by
    ext n; simp only [coeff_single_one_mul_derivative, coeff_smul, coeff_single, smul_eq_mul]
    split_ifs with h <;> simp [h]
  have hsmul : ((k : ℂ) • single (k : ℤ) (1 : ℂ)) • w =
      (k : ℂ) • (single (k : ℤ) (1 : ℂ) • w) :=
    funext fun i ↦ smul_mul_assoc (k : ℂ) (single (k : ℤ) (1 : ℂ)) (w i)
  have htheta : single (k : ℤ) (1 : ℂ) • thetaOp (single (1 : ℤ) (1 : ℂ) • M) w =
      single ((k : ℤ) + 1) (1 : ℂ) • rowOp M w := funext fun i ↦ by
    simp only [thetaOp, rowOp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vecDeriv_apply,
      Matrix.vecMul, dotProduct]
    have hsum : ∑ j : Fin r, w j * (single (1 : ℤ) (1 : ℂ) * M j i) =
        single (1 : ℤ) (1 : ℂ) * ∑ j : Fin r, w j * M j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Matrix.smul_apply, smul_eq_mul] at hsum ⊢
    rw [hsum, ← mul_sub, ← mul_assoc, single_mul_single, one_mul, add_comm (k : ℤ) 1]
  rw [hderiv, hsmul, htheta]

private def shiftDiv (f : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  single (-1 : ℤ) (1 : ℂ) * (f - HahnSeries.C (f.coeff 0))

private lemma isIntegralSeries_shiftDiv {f : ℂ⸨X⸩} (hf : IsIntegralSeries f) :
    IsIntegralSeries (shiftDiv f) := fun n hn ↦ by
  rw [shiftDiv, coeff_single_mul, one_mul, show n - -1 = n + 1 by omega, coeff_sub,
    HahnSeries.C_apply, coeff_single]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with hlt | heq
  · rw [hf (n + 1) hlt, ite_eq_right (by omega), sub_zero]
  · rw [heq, ite_eq_left rfl, sub_self]

private lemma eq_C_add_z_mul_shiftDiv (f : ℂ⸨X⸩) :
    f = HahnSeries.C (f.coeff 0) + single (1 : ℤ) (1 : ℂ) * shiftDiv f := by
  rw [shiftDiv, ← mul_assoc, single_mul_single, one_mul, add_neg_cancel, single_zero_one, one_mul]
  abel

private lemma zPow_rowOp_integral_coeffs {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ⸨X⸩) (hM : HasPoleOrderLe 1 M)
    (v₀ : Fin r → ℂ⸨X⸩) (hv₀ : ∀ i, IsIntegralSeries (v₀ i))
    (hLI : LinearIndependent ℂ⸨X⸩
      (fun i : Fin r ↦ single (i.1 : ℤ) (1 : ℂ) • (rowOp M)^[i.1] v₀))
    (d : Fin r → ℂ⸨X⸩)
    (hrel : single (r : ℤ) (1 : ℂ) • (rowOp M)^[r] v₀ +
      ∑ j : Fin r, d j • (single (j.1 : ℤ) (1 : ℂ) • (rowOp M)^[j.1] v₀) = 0) :
    ∀ j : Fin r, IsIntegralSeries (d j) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | _
  · intro j; exact j.elim0
  by_contra hnot; push Not at hnot; obtain ⟨j₁, hj₁⟩ := hnot
  have hj1_neg : (d j₁).order < 0 := by
    by_contra hge
    exact hj₁ fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (not_lt.mp hge))
  let negOrders : Finset ℤ := Finset.univ.image fun j : Fin r ↦ (d j).order
  have hneg_ne : negOrders.Nonempty :=
    ⟨(d j₁).order, Finset.mem_image_of_mem _ (Finset.mem_univ j₁)⟩
  let minOrd : ℤ := negOrders.min' hneg_ne
  obtain ⟨jmin, _, hjmin⟩ := Finset.mem_image.mp (Finset.min'_mem negOrders hneg_ne)
  have hminOrd_neg : minOrd < 0 :=
    lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))) hj1_neg
  let m₀ : ℤ := -minOrd
  have hm₀_pos : 1 ≤ m₀ := by dsimp only [m₀]; omega
  let p : Fin r → ℂ⸨X⸩ := fun j ↦ single m₀ (1 : ℂ) * d j
  have hp_int : ∀ j : Fin r, IsIntegralSeries (p j) := fun j n hn ↦ by
    rw [coeff_single_mul, one_mul]; apply HahnSeries.coeff_eq_zero_of_lt_order
    have hle := Finset.min'_le negOrders (d j).order
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    omega
  have hp_jmin : (p jmin).coeff 0 ≠ 0 := by
    rw [coeff_single_mul, one_mul, zero_sub]; dsimp only [m₀, minOrd]; rw [neg_neg, ← hjmin]
    refine HahnSeries.coeff_order_eq_zero.not.mpr fun h0 ↦ ?_
    rw [h0, HahnSeries.order_zero] at hjmin; exact hminOrd_neg.ne hjmin.symm
  let nonzeroConst : Finset (Fin r) := Finset.univ.filter fun j ↦ (p j).coeff 0 ≠ 0
  have hnz_ne : nonzeroConst.Nonempty :=
    ⟨jmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_jmin⟩⟩
  let k₀ : Fin r := nonzeroConst.max' hnz_ne
  have hk₀_nz : (p k₀).coeff 0 ≠ 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem nonzeroConst hnz_ne)).2
  have hk₀_gt : ∀ j : Fin r, k₀ < j → (p j).coeff 0 = 0 := fun j hj ↦ by
    by_contra hjnz
    exact (not_le.mpr hj)
      (Finset.le_max' nonzeroConst j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjnz⟩))
  let z : ℂ⸨X⸩ := single (1 : ℤ) (1 : ℂ)
  let A : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := z • M
  have hA_int : ∀ i j, IsIntegralSeries (A i j) := fun i j ↦ by
    simpa [A, z] using poleOrderLe_single_mul (k := 1) (N := 1) (hM i j)
  let u : ℕ → Fin r → ℂ⸨X⸩ := fun k ↦ single (k : ℤ) (1 : ℂ) • (rowOp M)^[k] v₀
  have hu_step : ∀ k : ℕ, u (k + 1) = thetaOp A (u k) - (k : ℂ) • u k := fun k ↦ by
    have hs := thetaOp_single_smul M k ((rowOp M)^[k] v₀)
    rw [show single (1 : ℤ) (1 : ℂ) • M = A from rfl] at hs
    have h1 : single ((k + 1 : ℕ) : ℤ) (1 : ℂ) • (rowOp M)^[k + 1] v₀ =
        single ((k : ℤ) + 1) (1 : ℂ) • rowOp M ((rowOp M)^[k] v₀) := by
      rw [Function.iterate_succ_apply' (rowOp M) k v₀, Nat.cast_add, Nat.cast_one]
    change u (k + 1) = _; dsimp only [u]; rw [h1]; exact eq_sub_of_add_eq' hs.symm
  have htheta_int : ∀ {w : Fin r → ℂ⸨X⸩}, (∀ i, IsIntegralSeries (w i)) →
      ∀ i, IsIntegralSeries (thetaOp A w i) := fun hw i ↦ by
    simp only [thetaOp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecDeriv_apply, Matrix.vecMul,
      dotProduct]
    exact isIntegralSeries_sub
      (isIntegralSeries_mul (isIntegralSeries_single (by omega) 1)
        (isIntegralSeries_derivative (hw i)))
      (isIntegralSeries_sum Finset.univ fun j _ ↦ isIntegralSeries_mul (hw j) (hA_int j i))
  have hu_int : ∀ k : ℕ, ∀ i, IsIntegralSeries (u k i) := by
    intro k; induction k with
    | zero => simpa [u] using hv₀
    | succ k ih =>
      intro i; rw [hu_step k, Pi.sub_apply]
      exact isIntegralSeries_sub (htheta_int ih i) (isIntegralSeries_smul _ (ih i))
  let gens : Set (Fin r → ℂ⸨X⸩) := {w | ∃ (f : ℂ⸨X⸩) (k : ℕ), IsIntegralSeries f ∧ w = f • u k}
  let W : Submodule ℂ (Fin r → ℂ⸨X⸩) := Submodule.span ℂ gens
  have hW_int : ∀ w ∈ W, ∀ i, IsIntegralSeries (w i) := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨f, k, hf, rfl⟩ := h; exact fun i ↦ isIntegralSeries_mul hf (hu_int k i)
    | zero => exact fun _ ↦ isIntegralSeries_zero
    | add _ _ _ _ ih1 ih2 => exact fun i ↦ isIntegralSeries_add (ih1 i) (ih2 i)
    | smul c _ _ ih => exact fun i ↦ isIntegralSeries_smul c (ih i)
  have hW_smul_int : ∀ {f : ℂ⸨X⸩} {w : Fin r → ℂ⸨X⸩},
      IsIntegralSeries f → w ∈ W → f • w ∈ W := fun {f} {w} hf hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g, k, hg, rfl⟩ := h
      rw [smul_smul]; exact Submodule.subset_span ⟨f * g, k, isIntegralSeries_mul hf hg, rfl⟩
    | zero => rw [smul_zero]; exact W.zero_mem
    | add _ _ _ _ ih1 ih2 => rw [smul_add]; exact W.add_mem ih1 ih2
    | smul c _ _ ih => rw [smul_comm]; exact W.smul_mem c ih
  have hW_gen : ∀ k : ℕ, u k ∈ W := fun k ↦
    Submodule.subset_span ⟨1, k, isIntegralSeries_one, (one_smul _ _).symm⟩
  have hW_theta : ∀ {w : Fin r → ℂ⸨X⸩}, w ∈ W → thetaOp A w ∈ W := fun {w} hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, k, hf, rfl⟩ := h
      rw [thetaOp_smul_laurent, show thetaOp A (u k) = (k : ℂ) • u k + u (k + 1) by
        rw [hu_step k]; abel, smul_add, smul_comm f (k : ℂ)]
      exact W.add_mem (Submodule.subset_span ⟨z * LaurentSeries.derivative ℂ f, k,
        isIntegralSeries_mul (isIntegralSeries_single (by omega) 1)
          (isIntegralSeries_derivative hf), rfl⟩)
        (W.add_mem (W.smul_mem (k : ℂ) (Submodule.subset_span ⟨f, k, hf, rfl⟩))
          (Submodule.subset_span ⟨f, k + 1, hf, rfl⟩))
    | zero =>
      have hz0 : thetaOp A 0 = 0 := by ext i; simp [thetaOp]
      rw [hz0]; exact W.zero_mem
    | add _ _ _ _ ih1 ih2 => rw [thetaOp_add]; exact W.add_mem ih1 ih2
    | smul c _ _ ih => rw [thetaOp_smul_complex]; exact W.smul_mem c ih
  let mulZ : (Fin r → ℂ⸨X⸩) →ₗ[ℂ] (Fin r → ℂ⸨X⸩) :=
    { toFun := (z • ·), map_add' := smul_add z, map_smul' := fun c x ↦ smul_comm z c x }
  let zW : Submodule ℂ (Fin r → ℂ⸨X⸩) := W.map mulZ
  let U₀ : Submodule ℂ (Fin r → ℂ⸨X⸩) := Submodule.span ℂ (Set.range fun j : Fin k₀.1 ↦ u j.1)
  have hk₀_decomp : u k₀.1 ∈ U₀ ⊔ zW := by
    let c₀ : ℂ := (p k₀).coeff 0
    have hrel_p : single m₀ (1 : ℂ) • u r + ∑ j : Fin r, p j • u j.1 = 0 := by
      simpa only [smul_zero, smul_add, Finset.smul_sum, smul_smul, mul_assoc, p, u] using
        congrArg (fun v : Fin r → ℂ⸨X⸩ ↦ single m₀ (1 : ℂ) • v) hrel
    have hm₀_split : single m₀ (1 : ℂ) = z * single (m₀ - 1) (1 : ℂ) := by
      rw [single_mul_single, one_mul, show (1 : ℤ) + (m₀ - 1) = m₀ by omega]
    let rem : Fin r → ℂ⸨X⸩ :=
      -(single (m₀ - 1) (1 : ℂ) • u r + ∑ j : Fin r, shiftDiv (p j) • u j.1)
    have hrem_mem : rem ∈ W := W.neg_mem (W.add_mem
      (hW_smul_int (isIntegralSeries_single (by omega) 1) (hW_gen r))
      (W.sum_mem fun j _ ↦ hW_smul_int (isIntegralSeries_shiftDiv (hp_int j)) (hW_gen j.1)))
    let pc : Fin k₀.1 → ℂ := fun j ↦ (p ⟨j.1, j.isLt.trans k₀.isLt⟩).coeff 0
    have hsplit_C : ∑ j : Fin r, (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1 =
        (HahnSeries.C c₀ : ℂ⸨X⸩) • u k₀.1 +
          ∑ j : Fin k₀.1, (HahnSeries.C (pc j) : ℂ⸨X⸩) • u j.1 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin r ↦ (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1) (Finset.mem_univ k₀)]
      congr 1
      have herase : ∑ j ∈ Finset.univ.erase k₀, (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1 =
          ∑ j ∈ Finset.univ.filter (· < k₀), (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1 := by
        symm
        refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩
        · have hne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
          have hnlt : ¬ j < k₀ := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          have hgt : k₀ < j := lt_of_le_of_ne (not_lt.mp hnlt) hne.symm
          rw [hk₀_gt j hgt, map_zero, zero_smul]
      rw [herase]
      rcases Nat.eq_zero_or_pos k₀.1 with hk0_zero | hk0_pos
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro j; exact Fin.elim0 (hk0_zero ▸ j)
        · intro j hj
          have hlt : j.1 < k₀.1 := (Finset.mem_filter.mp hj).2
          omega
      · refine Finset.sum_nbij' (fun j : Fin r ↦
            if h : j.1 < k₀.1 then ⟨j.1, h⟩ else ⟨0, hk0_pos⟩)
          (fun j : Fin k₀.1 ↦ ⟨j.1, j.isLt.trans k₀.isLt⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j hj ↦ by
            have hlt : j.1 < k₀.1 := (Finset.mem_filter.mp hj).2
            ext; simp [hlt])
          (fun j _ ↦ by ext; simp [j.isLt])
          (fun j hj ↦ by
            have hlt : j.1 < k₀.1 := (Finset.mem_filter.mp hj).2
            simp [hlt, pc])
    have hcomb : (HahnSeries.C c₀ : ℂ⸨X⸩) • u k₀.1 +
          ∑ j : Fin k₀.1, (HahnSeries.C (pc j) : ℂ⸨X⸩) • u j.1 =
        z • rem := by
      rw [← hsplit_C]
      have hsplit_p_sum : ∑ j : Fin r, p j • u j.1 =
          (∑ j : Fin r, (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1) +
            ∑ j : Fin r, z • (shiftDiv (p j) • u j.1) := by
        rw [← Finset.sum_add_distrib (s := Finset.univ)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          conv_lhs => rw [eq_C_add_z_mul_shiftDiv (p j)]
          rw [add_smul, mul_smul z (shiftDiv (p j)) (u j.1)]
      rw [hm₀_split, mul_smul z (single (m₀ - 1) (1 : ℂ)) (u r), hsplit_p_sum,
        ← Finset.smul_sum] at hrel_p
      refine eq_of_sub_eq_zero ?_
      calc ∑ j : Fin r, (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1 - z • rem
          = z • (single (m₀ - 1) (1 : ℂ) • u r) + ((∑ j : Fin r,
              (HahnSeries.C ((p j).coeff 0) : ℂ⸨X⸩) • u j.1) +
                z • ∑ j : Fin r, shiftDiv (p j) • u j.1) := by
            simp only [rem, smul_neg, sub_neg_eq_add, smul_add]; abel
        _ = 0 := hrel_p
    have hdiv := congrArg (fun v : Fin r → ℂ⸨X⸩ ↦ c₀⁻¹ • v) hcomb
    have hc₀_ne : c₀ ≠ 0 := hk₀_nz
    have hc₀ : c₀⁻¹ • ((HahnSeries.C c₀ : ℂ⸨X⸩) • u k₀.1) = u k₀.1 :=
      funext fun _ ↦ by simp [smul_smul, inv_mul_cancel₀ hc₀_ne]
    have hsum : c₀⁻¹ • ∑ j : Fin k₀.1, (HahnSeries.C (pc j) : ℂ⸨X⸩) • u j.1 =
        ∑ j : Fin k₀.1, (c₀⁻¹ * pc j) • u j.1 := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ funext fun _ ↦ by simp [smul_smul]
    rw [smul_add, hc₀, hsum, smul_comm c₀⁻¹ z rem] at hdiv
    refine Submodule.mem_sup.mpr ⟨∑ j : Fin k₀.1, (-(c₀⁻¹ * pc j)) • u j.1,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
      z • (c₀⁻¹ • rem), ⟨c₀⁻¹ • rem, W.smul_mem _ hrem_mem, rfl⟩, ?_⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib]; rw [eq_sub_of_add_eq hdiv]; abel
  have hiter_decomp : ∀ k : ℕ, u k ∈ U₀ ⊔ zW := fun k ↦ by
    induction k with
    | zero =>
      by_cases hk0 : 0 < k₀.1
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨0, hk0⟩, rfl⟩)
      · have hk0' : k₀.1 = 0 := by omega
        simpa [hk0'] using hk₀_decomp
    | succ k ih =>
      have hU_step : ∀ l ∈ U₀, thetaOp A l - (k : ℂ) • l ∈ U₀ ⊔ zW := fun l hl ↦ by
        induction hl using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨j, rfl⟩ := h
          rw [show thetaOp A (u j.1) - (k : ℂ) • u j.1 =
            ((j.1 : ℂ) - k) • u j.1 + u (j.1 + 1) by rw [hu_step j.1, sub_smul]; abel]
          refine Submodule.add_mem _ (Submodule.mem_sup_left
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))) ?_
          by_cases hj1 : j.1 + 1 < k₀.1
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1 + 1, hj1⟩, rfl⟩)
          · rw [show j.1 + 1 = k₀.1 by omega]; exact hk₀_decomp
        | zero =>
          have hz0 : thetaOp A 0 = 0 := by ext i; simp [thetaOp]
          rw [hz0, smul_zero, sub_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 =>
          rw [thetaOp_add, smul_add, add_sub_add_comm]; exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih1 =>
          rw [thetaOp_smul_complex, smul_comm (k : ℂ) c, ← smul_sub]
          exact Submodule.smul_mem _ c ih1
      rw [hu_step k]; obtain ⟨l, hl, y, hy, hsum⟩ := Submodule.mem_sup.mp ih
      obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hy
      rw [← hsum, thetaOp_add, smul_add, add_sub_add_comm]
      refine Submodule.add_mem _ (hU_step l hl) (Submodule.mem_sup_right
        ⟨w' + thetaOp A w' - (k : ℂ) • w',
          W.sub_mem (W.add_mem hw' (hW_theta hw')) (W.smul_mem _ hw'), ?_⟩)
      change z • (w' + thetaOp A w' - (k : ℂ) • w') = thetaOp A (z • w') - (k : ℂ) • (z • w')
      rw [thetaOp_single_one_smul, smul_sub z, smul_add z, smul_comm z (k : ℂ) w']
  have hW_decomp : ∀ w ∈ W, ∃ (α : Fin k₀.1 → ℂ) (w' : Fin r → ℂ⸨X⸩),
      w' ∈ W ∧ w = (∑ j : Fin k₀.1, α j • u j.1) + z • w' := fun w hw ↦ by
    have hmem : w ∈ U₀ ⊔ zW := by
      induction hw using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨g, k, hg, rfl⟩ := h
        obtain ⟨l, hl, y, hy, hsum⟩ := Submodule.mem_sup.mp (hiter_decomp k)
        obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hy
        have hC1 : (HahnSeries.C (g.coeff 0) : ℂ⸨X⸩) • l = g.coeff 0 • l := funext fun i ↦ by
          rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, HahnSeries.C_mul_eq_smul]
        have hC2 : (HahnSeries.C (g.coeff 0) : ℂ⸨X⸩) • (z • w') = z • (g.coeff 0 • w') :=
          funext fun i ↦ by
            rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              HahnSeries.C_mul_eq_smul]
            exact (mul_smul_comm (g.coeff 0) z (w' i)).symm
        have heqg : g • u k = g.coeff 0 • l + z • (g.coeff 0 • w' + shiftDiv g • u k) := by
          nth_rw 1 [eq_C_add_z_mul_shiftDiv g]
          rw [show single (1 : ℤ) (1 : ℂ) = z from rfl, add_smul]
          conv_lhs => arg 1; rw [← hsum, show mulZ w' = z • w' from rfl, smul_add, hC1, hC2]
          rw [mul_smul z (shiftDiv g) (u k), smul_add z]; abel
        rw [heqg]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hl))
          (Submodule.mem_sup_right ⟨_, W.add_mem (W.smul_mem _ hw')
            (hW_smul_int (isIntegralSeries_shiftDiv hg) (hW_gen k)), rfl⟩)
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
      | smul c _ _ ih => exact Submodule.smul_mem _ c ih
    obtain ⟨l, hl, y, hy, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hl
    exact ⟨α, w', hw', hsum.symm⟩
  let WType := {w : Fin r → ℂ⸨X⸩ // w ∈ W}
  let stepFn : WType → (Fin k₀.1 → ℂ) × WType := fun w ↦
    let h := hW_decomp w.1 w.2; (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)
  let seqW : ℕ → WType := Nat.rec ⟨u k₀.1, hW_gen k₀.1⟩ fun _ w ↦ (stepFn w).2
  let coeffSeq : ℕ → Fin k₀.1 → ℂ := fun n ↦ (stepFn (seqW n)).1
  have hseqW_step : ∀ n : ℕ, (seqW n).1 =
      (∑ j : Fin k₀.1, coeffSeq n j • u j.1) + z • (seqW (n + 1)).1 := fun n ↦
    (hW_decomp (seqW n).1 (seqW n).2).choose_spec.choose_spec.2
  let f : Fin k₀.1 → ℂ⸨X⸩ := fun j ↦ (PowerSeries.mk fun n ↦ coeffSeq n j : ℂ⸨X⸩)
  have hf_int : ∀ j, IsIntegralSeries (f j) := fun j ↦
    isIntegralSeries_iff_exists_powerSeries.mpr ⟨_, rfl⟩
  have happrox : ∀ N : ℕ, u k₀.1 =
      (∑ j : Fin k₀.1, (∑ n ∈ Finset.range N, coeffSeq n j • z ^ n) • u j.1) +
        z ^ N • (seqW N).1 := fun N ↦ by
    induction N with
    | zero => simp [seqW]
    | succ N ih =>
      have hcs : ∀ j : Fin k₀.1,
          z ^ N • (coeffSeq N j • u j.1) = (coeffSeq N j • z ^ N) • u j.1 :=
        fun j ↦ funext fun i ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, smul_mul_assoc, mul_comm (z ^ N)]
      calc u k₀.1
          = (∑ j : Fin k₀.1, (∑ n ∈ Finset.range N, coeffSeq n j • z ^ n) • u j.1) +
              (z ^ N • ∑ j : Fin k₀.1, coeffSeq N j • u j.1 +
                (z ^ N * z) • (seqW (N + 1)).1) := by
            rw [ih, hseqW_step N, smul_add, smul_smul]
        _ = (∑ j : Fin k₀.1, ((∑ n ∈ Finset.range N, coeffSeq n j • z ^ n) • u j.1 +
              (coeffSeq N j • z ^ N) • u j.1)) + z ^ (N + 1) • (seqW (N + 1)).1 := by
            rw [Finset.smul_sum, ← pow_succ, ← add_assoc, ← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcs j]
        _ = (∑ j : Fin k₀.1, (∑ n ∈ Finset.range (N + 1), coeffSeq n j • z ^ n) • u j.1) +
              z ^ (N + 1) • (seqW (N + 1)).1 := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_range_succ, add_smul]
  have hspan_eq : u k₀.1 = ∑ j : Fin k₀.1, f j • u j.1 := funext fun i ↦ by
    ext m; let N : ℕ := m.toNat + 1
    have hdiff : (u k₀.1 - ∑ j : Fin k₀.1, f j • u j.1) i =
        (z ^ N • (seqW N).1) i -
          ∑ j : Fin k₀.1, (f j - ∑ n ∈ Finset.range N, coeffSeq n j • z ^ n) * u j.1 i := by
      conv_lhs => rw [happrox N]
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib]; ring
    have hterm1 : ((z ^ N • (seqW N).1) i).coeff m = 0 := by
      have hzpow : z ^ N = single (N : ℤ) (1 : ℂ) := by simp [z, single_pow]
      rw [Pi.smul_apply, smul_eq_mul, hzpow, coeff_single_mul, one_mul]
      exact hW_int (seqW N).1 (seqW N).2 i (m - N) (by dsimp only [N]; omega)
    have hterm2 : ∀ j ∈ Finset.univ,
        ((f j - ∑ n ∈ Finset.range N, coeffSeq n j • z ^ n) * u j.1 i).coeff m = 0 := fun j _ ↦ by
      have hf_trunc : PoleOrderLe (-N) (f j - ∑ n ∈ Finset.range N, coeffSeq n j • z ^ n) := by
        intro l hl; rw [coeff_sub, coeff_sum]
        rcases lt_or_ge l 0 with hl0 | hl0
        · rw [(hf_int j) l hl0, zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          have hzn : z ^ n = single (n : ℤ) (1 : ℂ) := by simp [z, single_pow]
          rw [coeff_smul, hzn, coeff_single_of_ne (by omega), smul_zero]
        · obtain ⟨l₀, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
          rw [Finset.sum_eq_single l₀]
          · simp [f, z, single_pow, coeff_coe_powerSeries, coeff_single_same]
          · intro n _ hnl₀
            have hzn : z ^ n = single (n : ℤ) (1 : ℂ) := by simp [z, single_pow]
            rw [coeff_smul, hzn, coeff_single_of_ne (by exact_mod_cast hnl₀.symm), smul_zero]
          · intro hmem
            exact (hmem (Finset.mem_range.mpr (by dsimp only [N] at hl; omega))).elim
      exact (poleOrderLe_mul hf_trunc (poleOrderLe_zero_iff.mpr (hu_int j.1 i))) m
        (by dsimp only [N]; omega)
    apply eq_of_sub_eq_zero
    rw [← coeff_sub, ← Pi.sub_apply, hdiff, coeff_sub, coeff_sum, hterm1, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero hterm2
  let c_lin : Fin r → ℂ⸨X⸩ := fun i ↦
    (if i = k₀ then 1 else 0) - if h : i.1 < k₀.1 then f ⟨i.1, h⟩ else 0
  have hc_sum : ∑ i : Fin r, c_lin i • u i.1 = 0 := by
    have h1 : ∑ i : Fin r, (if i = k₀ then (1 : ℂ⸨X⸩) else 0) • u i.1 = u k₀.1 := by
      rw [Finset.sum_eq_single k₀ (fun i _ hi ↦ by simp [hi])
        (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      simp
    have h2 : ∑ i : Fin r, (if h : i.1 < k₀.1 then f ⟨i.1, h⟩ else 0) • u i.1 =
        ∑ j : Fin k₀.1, f j • u j.1 := by
      have hfilt : ∑ i : Fin r, (if h : i.1 < k₀.1 then f ⟨i.1, h⟩ else 0) • u i.1 =
          ∑ i ∈ Finset.univ.filter (· < k₀),
            (if h : i.1 < k₀.1 then f ⟨i.1, h⟩ else 0) • u i.1 := by
        symm
        refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun i _ hnot ↦ ?_
        have hnlt : ¬ i.1 < k₀.1 := fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        simp [hnlt]
      rw [hfilt]
      rcases Nat.eq_zero_or_pos k₀.1 with hk0_zero | hk0_pos
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro j; exact Fin.elim0 (hk0_zero ▸ j)
        · intro i hi
          have hlt : i.1 < k₀.1 := (Finset.mem_filter.mp hi).2
          omega
      · refine Finset.sum_nbij' (fun i : Fin r ↦
            if h : i.1 < k₀.1 then ⟨i.1, h⟩ else ⟨0, hk0_pos⟩)
          (fun j : Fin k₀.1 ↦ ⟨j.1, j.isLt.trans k₀.isLt⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun i hi ↦ by
            have hlt : i.1 < k₀.1 := (Finset.mem_filter.mp hi).2
            ext; simp [hlt])
          (fun j _ ↦ by ext; simp [j.isLt])
          (fun i hi ↦ by
            have hlt : i.1 < k₀.1 := (Finset.mem_filter.mp hi).2
            simp [hlt])
    simp_rw [c_lin, sub_smul, Finset.sum_sub_distrib, h1, h2, hspan_eq, sub_self]
  have hk₀_zero := linearIndependent_iff'.mp hLI Finset.univ c_lin (by simpa [u] using hc_sum) k₀
    (Finset.mem_univ k₀)
  simp [c_lin] at hk₀_zero

/-- **Fuchs' valuation criterion**: if the companion connection of
`y^{(r)} + a_1 y^{(r-1)} + ... + a_r y = 0` is formally regular singular, then every coefficient
`a_k` (`k : Fin r`) has pole order at most `k + 1` (`val_z(a_k) ≥ -(k + 1)`). -/
theorem fuchs_criterion {r : ℕ} (a : Fin r → ℂ⸨X⸩)
    (hreg : FormalRegularSingular (companionMatrix a)) :
    ∀ k : Fin r, PoleOrderLe (k.1 + 1) (a k) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro k; exact k.elim0
  obtain ⟨G, hG, hpole⟩ := hreg
  let N : ℤ := ∑ i : Fin r, ∑ j : Fin r, (-(G i j).order).toNat
  let SN : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := diagSingle (fun _ ↦ N)
  have hSN : IsUnit SN := isUnit_diagSingle (fun _ ↦ N)
  let G' : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := G * SN
  have hG' : IsUnit G' := hG.mul hSN
  have hG'_int : ∀ i j, IsIntegralSeries (G' i j) := fun i j n _ ↦ by
    simp only [G', SN, diagSingle_def, Matrix.mul_diagonal]
    rw [show (G i j * single N (1 : ℂ)).coeff n =
      (single N (1 : ℂ) * G i j).coeff n by rw [mul_comm]]
    rw [coeff_single_mul, one_mul]; apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 := Finset.single_le_sum (f := fun j : Fin r ↦ (-(G i j).order).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i : Fin r ↦ ∑ j : Fin r, (-(G i j).order).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hNle : ((-(G i j).order).toNat : ℤ) ≤ N := by dsimp only [N]; exact_mod_cast h1.trans h2
    omega
  let M' : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := gaugeAct (companionMatrix a) G'
  have hM' : HasPoleOrderLe 1 M' := by
    rw [show M' = gaugeAct (gaugeAct (companionMatrix a) G) SN from
      (gaugeAct_mul (companionMatrix a) G SN hG hSN).symm, gaugeAct_def]
    refine hasPoleOrderLe_add ?_ ?_
    · intro i j; simp only [SN, inv_diagSingle]; simp only [diagSingle_def]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (single (-N) (1 : ℂ)) _, mul_assoc,
        single_mul_single, one_mul, neg_add_cancel, single_zero_one, mul_one]; exact hpole i j
    · intro i j; dsimp only [SN]; rw [diagSingle_inv_mul_matDeriv]; split_ifs
      · exact poleOrderLe_single (N := 1) (k := -1) le_rfl _
      · exact poleOrderLe_zero_series 1
  have hKeq : companionMatrix a * G' + matDeriv G' = G' * M' := (mul_gaugeAct _ G' hG').symm
  let v : Fin r → (Fin r → ℂ⸨X⸩) := fun i ↦ G'.row i
  have hv_succ : ∀ i : Fin r, (hi : i.1 + 1 < r) →
      v ⟨i.1 + 1, hi⟩ = rowOp M' (v i) := fun i hi ↦ funext fun l ↦ by
    have hrow := congrFun (congrFun hKeq i) l
    simp only [Matrix.add_apply, Matrix.mul_apply, matDeriv_apply] at hrow
    have hKG : ∑ j : Fin r, companionMatrix a i j * G' j l = -G' ⟨i.1 + 1, hi⟩ l := by
      rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩
        (fun j _ hj ↦ by have hne : i.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
                         simp [companionMatrix, hi, hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [companionMatrix, hi]
    rw [hKG] at hrow
    simp only [rowOp, Pi.sub_apply, vecDeriv_apply, Matrix.vecMul, dotProduct, v, Matrix.row_apply]
    exact eq_sub_of_add_eq' (by rw [← hrow]; ring)
  let v₀ : Fin r → ℂ⸨X⸩ := v ⟨0, hr⟩
  have hv_iter : ∀ (k : ℕ) (hk : k < r), v ⟨k, hk⟩ = (rowOp M')^[k] v₀ := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; rw [Function.iterate_succ_apply' (rowOp M') k v₀, ← ih (Nat.lt_of_succ_lt hk)]
      exact hv_succ ⟨k, Nat.lt_of_succ_lt hk⟩ hk
  let c : Fin r → ℂ⸨X⸩ := fun j ↦ a ⟨r - 1 - j.1, by omega⟩
  have hrow_last : (rowOp M')^[r] v₀ + ∑ j : Fin r, c j • (rowOp M')^[j.1] v₀ = 0 :=
    funext fun l ↦ by
      have hlast := congrFun (congrFun hKeq ⟨r - 1, by omega⟩) l
      simp only [Matrix.add_apply, Matrix.mul_apply, matDeriv_apply] at hlast
      have hKG : ∑ j : Fin r, companionMatrix a ⟨r - 1, by omega⟩ j * G' j l =
          ∑ j : Fin r, c j * ((rowOp M')^[j.1] v₀ l) := Finset.sum_congr rfl fun j _ ↦ by
        simp only [companionMatrix, Matrix.of_apply,
          show ¬ ((r - 1) + 1 < r) by omega, ↓reduceIte, c]
        have hvj : G' j l = (rowOp M')^[j.1] v₀ l := by rw [← hv_iter j.1 j.isLt]; rfl
        rw [hvj]
      have hderiv_last : LaurentSeries.derivative ℂ (G' ⟨r - 1, by omega⟩ l) -
          ∑ m : Fin r, G' ⟨r - 1, by omega⟩ m * M' m l = ((rowOp M')^[r] v₀) l := by
        have hsub : (rowOp M')^[r] v₀ = rowOp M' (v ⟨r - 1, by omega⟩) := by
          rw [hv_iter (r - 1) (Nat.sub_lt hr Nat.one_pos),
            ← Function.iterate_succ_apply' (rowOp M')]
          congr 1; omega
        rw [hsub]; rfl
      rw [hKG] at hlast
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hderiv_last]
      calc _ = (∑ j : Fin r, c j * ((rowOp M')^[j.1] v₀ l) +
              LaurentSeries.derivative ℂ (G' ⟨r - 1, by omega⟩ l)) -
            ∑ m : Fin r, G' ⟨r - 1, by omega⟩ m * M' m l := by ring
        _ = 0 := by rw [hlast, sub_self]
  have hLI_row : LinearIndependent ℂ⸨X⸩ (fun i : Fin r ↦ (rowOp M')^[i.1] v₀) := by
    rw [linearIndependent_iff']; intro s γ hγ i hi
    let γ' : Fin r → ℂ⸨X⸩ := fun j ↦ if j ∈ s then γ j else 0
    have hsum_all : ∑ j : Fin r, γ' j • (rowOp M')^[j.1] v₀ = 0 := by
      simpa [γ', ite_smul, Finset.sum_ite_mem, Finset.univ_inter] using hγ
    have hvec : γ' ᵥ* G' = 0 := funext fun l ↦ by
      have h0 := congrFun hsum_all l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Matrix.vecMul, dotProduct]
      exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by
        have hvj : G' j l = (rowOp M')^[j.1] v₀ l := by rw [← hv_iter j.1 j.isLt]; rfl
        rw [hvj]) h0
    have hmul := congrArg (· ᵥ* G'⁻¹) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G' ((Matrix.isUnit_iff_isUnit_det G').mp hG'),
      Matrix.vecMul_one, Matrix.zero_vecMul] at hmul
    simpa [γ', hi] using congrFun hmul i
  have hLI_u : LinearIndependent ℂ⸨X⸩
      (fun j : Fin r ↦ single (j.1 : ℤ) (1 : ℂ) • (rowOp M')^[j.1] v₀) := by
    rw [linearIndependent_iff']; intro s γ hγ i hi
    have hγ' : ∑ j ∈ s, (γ j * single (j.1 : ℤ) (1 : ℂ)) • (rowOp M')^[j.1] v₀ = 0 := by
      simpa [smul_smul] using hγ
    have h0 := linearIndependent_iff'.mp hLI_row s _ hγ' i hi
    rw [mul_eq_zero] at h0
    exact h0.resolve_right fun hs ↦ one_ne_zero (α := ℂ) (by
      simpa [coeff_single_same] using congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff (i.1 : ℤ)) hs)
  let cScaled : Fin r → ℂ⸨X⸩ := fun j ↦ single ((r : ℤ) - j.1) (1 : ℂ) * c j
  have hrow_scaled : single (r : ℤ) (1 : ℂ) • (rowOp M')^[r] v₀ +
      ∑ j : Fin r, cScaled j • (single (j.1 : ℤ) (1 : ℂ) • (rowOp M')^[j.1] v₀) = 0 := by
    have hs := congrArg (fun v : Fin r → ℂ⸨X⸩ ↦ single (r : ℤ) (1 : ℂ) • v) hrow_last
    simp only [smul_zero, smul_add, Finset.smul_sum] at hs
    rw [← hs]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1
    rw [show single (r : ℤ) (1 : ℂ) * c j = cScaled j * single (j.1 : ℤ) (1 : ℂ) by
      dsimp only [cScaled]; rw [mul_assoc, mul_comm (c j), ← mul_assoc, single_mul_single, one_mul,
        sub_add_cancel]]
  have hcScaled_int := zPow_rowOp_integral_coeffs M' hM' v₀ (fun i ↦ hG'_int ⟨0, hr⟩ i) hLI_u
    cScaled hrow_scaled
  intro k
  let j : Fin r := ⟨r - 1 - k.1, by omega⟩
  have hj_int : PoleOrderLe 0 (single ((k.1 + 1 : ℕ) : ℤ) (1 : ℂ) * a k) := by
    have hexp : (r : ℤ) - (j.1 : ℤ) = ((k.1 + 1 : ℕ) : ℤ) := by dsimp only [j]; omega
    have hidx : (⟨r - 1 - j.1, by omega⟩ : Fin r) = k := by ext; dsimp [j]; omega
    simpa [cScaled, c, hexp, hidx] using hcScaled_int j
  exact (poleOrderLe_single_mul_iff (k := (k.1 + 1 : ℕ)) (N := k.1 + 1) (f := a k)).mp
    (by simpa using hj_int)

/-- Converse of Fuchs' valuation criterion: pole-order bounds `PoleOrderLe (k + 1) (a k)` imply
formal regular singularity of `companionMatrix a`. -/
theorem fuchs_criterion_converse {r : ℕ} (a : Fin r → ℂ⸨X⸩)
    (ha : ∀ k : Fin r, PoleOrderLe (k.1 + 1) (a k)) :
    FormalRegularSingular (companionMatrix a) := by
  let S : Matrix (Fin r) (Fin r) ℂ⸨X⸩ := diagSingle (fun i : Fin r ↦ -(i.1 : ℤ))
  refine ⟨S, isUnit_diagSingle _, fun i j ↦ ?_⟩
  rw [gaugeAct_def, Matrix.add_apply]; refine poleOrderLe_add ?_ ?_
  · have hmul : (S⁻¹ * companionMatrix a * S) i j =
        single ((i.1 : ℤ) - (j.1 : ℤ)) (1 : ℂ) * companionMatrix a i j := by
      simp only [S, inv_diagSingle]; simp only [diagSingle_def]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (single (-(-(i.1 : ℤ))) (1 : ℂ)) _,
        mul_assoc, single_mul_single, one_mul, mul_comm (companionMatrix a i j), neg_neg,
        show (i.1 : ℤ) + -(j.1 : ℤ) = (i.1 : ℤ) - (j.1 : ℤ) by ring]
    rw [hmul]
    by_cases hi : i.1 + 1 < r
    · by_cases hij : i.1 + 1 = j.1
      · simp only [companionMatrix, Matrix.of_apply, ite_eq_left hi, ite_eq_left hij,
          show (i.1 : ℤ) - (j.1 : ℤ) = -1 by omega, mul_neg, mul_one]
        exact poleOrderLe_neg (poleOrderLe_single (N := 1) (k := -1) le_rfl 1)
      · rw [show companionMatrix a i j = 0 by simp [companionMatrix, hi, hij], mul_zero]
        exact poleOrderLe_zero_series 1
    · have hi_lt : i.1 < r := i.isLt; have hj_lt : j.1 < r := j.isLt
      let k : Fin r := ⟨r - 1 - j.1, by omega⟩
      have hk_le : (k.1 : ℤ) + 1 - ((r - 1 - j.1 : ℕ) : ℤ) ≤ 1 := by dsimp only [k]; omega
      simp only [companionMatrix, Matrix.of_apply, ite_eq_right hi]
      rw [show (i.1 : ℤ) - (j.1 : ℤ) = (r - 1 - j.1 : ℕ) by omega]
      exact poleOrderLe_mono hk_le
        (poleOrderLe_single_mul (k := (r - 1 - j.1 : ℕ)) (N := (k.1 : ℤ) + 1) (ha k))
  · have hs_eq : (S⁻¹ * matDeriv S) i j =
        ((diagSingle fun k : Fin r ↦ -(k.1 : ℤ))⁻¹ *
          matDeriv (diagSingle fun k : Fin r ↦ -(k.1 : ℤ))) i j := rfl
    rw [hs_eq, diagSingle_inv_mul_matDeriv]; split_ifs
    · exact poleOrderLe_single (N := 1) (k := -1) le_rfl _
    · exact poleOrderLe_zero_series 1

/-- **Fuchs' theorem**: `companionMatrix a` is formally regular singular if and only if every
coefficient `a k` has pole order at most `k + 1`. -/
theorem fuchs_criterion_iff {r : ℕ} (a : Fin r → ℂ⸨X⸩) :
    FormalRegularSingular (companionMatrix a) ↔ ∀ k : Fin r, PoleOrderLe (k.1 + 1) (a k) :=
  ⟨fuchs_criterion a, fuchs_criterion_converse a⟩

/-- Explicit `2 × 2` matrix constructor over `ℂ⸨X⸩` avoiding nested `!![...]` notation. -/
def mat2 (a b c d : ℂ⸨X⸩) : Matrix (Fin 2) (Fin 2) ℂ⸨X⸩ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] lemma mat2_00 (a b c d : ℂ⸨X⸩) : mat2 a b c d 0 0 = a := rfl

@[simp] lemma mat2_01 (a b c d : ℂ⸨X⸩) : mat2 a b c d 0 1 = b := rfl

@[simp] lemma mat2_10 (a b c d : ℂ⸨X⸩) : mat2 a b c d 1 0 = c := rfl

@[simp] lemma mat2_11 (a b c d : ℂ⸨X⸩) : mat2 a b c d 1 1 = d := rfl

private lemma ext_fin_two {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with _ | ⟨_ | i⟩ <;> rcases j with _ | ⟨_ | j⟩
  · exact h00
  · exact h01
  · omega
  · exact h10
  · exact h11
  · omega
  · omega
  · omega
  · omega

/-- Gauge equivalence between the column-companion matrix `mat2 0 f 1 g` and the row-companion
matrix `companionMatrix ![g, dg/dz - f]`. -/
theorem companion2_gauge_eq (f g : ℂ⸨X⸩) :
    gaugeAct (mat2 0 f 1 g) (mat2 (-g) (-1) 1 0) =
      companionMatrix ![g, LaurentSeries.derivative ℂ g - f] := by
  let G : Matrix (Fin 2) (Fin 2) ℂ⸨X⸩ := mat2 (-g) (-1) 1 0
  have hGinv : G⁻¹ = mat2 0 1 (-1) (-g) := Matrix.inv_eq_right_inv <| by
    refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, G, Fin.sum_univ_two]
  rw [gaugeAct_def, hGinv]
  refine ext_fin_two ?_ ?_ ?_ ?_ <;>
    simp [Matrix.add_apply, Matrix.mul_apply, matDeriv_apply, companionMatrix,
      Fin.sum_univ_two, hasseDeriv_one_eq_zero, sub_eq_neg_add]

/-- **Cyclic vector obstruction (`2 × 2`)**: if `mat2 0 (γ z^{-3} + f_rem) 1 g` with
`PoleOrderLe 2 f_rem` and `PoleOrderLe 1 g` is formally regular singular, then `γ = 0`. -/
theorem companion2_obstruction (γ : ℂ) (f f_rem g : ℂ⸨X⸩)
    (hf : f = single (-3) γ + f_rem) (hf_rem : PoleOrderLe 2 f_rem) (hg : PoleOrderLe 1 g)
    (hreg : FormalRegularSingular (mat2 0 f 1 g)) : γ = 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℂ⸨X⸩ := mat2 (-g) (-1) 1 0
  have hG : IsUnit G := isUnit_iff_exists_inv.mpr ⟨mat2 0 1 (-1) (-g), by
    refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, G, Fin.sum_univ_two]⟩
  have hreg' : FormalRegularSingular (companionMatrix ![g, LaurentSeries.derivative ℂ g - f]) := by
    rw [← companion2_gauge_eq f g]; exact (formalRegularSingular_gaugeAct _ G hG).mpr hreg
  have hpole := fuchs_criterion ![g, LaurentSeries.derivative ℂ g - f] hreg' 1
  simp only [Fin.val_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hpole
  have hf_pole : PoleOrderLe 2 f := by
    simpa using poleOrderLe_sub (poleOrderLe_derivative hg) hpole
  have hsing_pole : PoleOrderLe 2 (single (-3 : ℤ) γ) := by
    simpa [hf] using poleOrderLe_sub hf_pole hf_rem
  have hc : (single (-3 : ℤ) γ).coeff (-3) = 0 := hsing_pole (-3) (by omega)
  simpa [coeff_single_same] using hc

/-- **Regular nilpotent `2 × 2` residue obstruction**: if `K` is a formally regular-singular
`2 × 2` connection with `K 0 1 = z^{-2} + O(z^{-1})`, `PoleOrderLe 1 (K 0 0)`,
`PoleOrderLe 1 (K 1 1)`, and `K 1 0 = γ z^{-1} + O(1)`, then `γ = 0`. -/
theorem nilpotent2_obstruction (K : Matrix (Fin 2) (Fin 2) ℂ⸨X⸩) (γ : ℂ) (k01_rem k10_rem : ℂ⸨X⸩)
    (hk01 : K 0 1 = single (-2) (1 : ℂ) + k01_rem) (hk01_rem : PoleOrderLe 1 k01_rem)
    (hk00 : PoleOrderLe 1 (K 0 0)) (hk11 : PoleOrderLe 1 (K 1 1))
    (hk10 : K 1 0 = single (-1) γ + k10_rem) (hk10_rem : PoleOrderLe 0 k10_rem)
    (hreg : FormalRegularSingular K) : γ = 0 := by
  let a : ℂ⸨X⸩ := K 0 0
  let b : ℂ⸨X⸩ := K 0 1
  let c : ℂ⸨X⸩ := K 1 0
  let d : ℂ⸨X⸩ := K 1 1
  have hb_ne : b ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) (by
    simpa [b, hk01, hk01_rem (-2) (by omega)] using congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff (-2)) h0)
  have hb_cancel : b⁻¹ * b = 1 := inv_mul_cancel₀ hb_ne
  let H : Matrix (Fin 2) (Fin 2) ℂ⸨X⸩ := mat2 0 b 1 d
  let Hinv : Matrix (Fin 2) (Fin 2) ℂ⸨X⸩ := mat2 (-(b⁻¹ * d)) 1 b⁻¹ 0
  have hHHinv : H * Hinv = 1 := by
    refine ext_fin_two ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, H, Hinv, Fin.sum_univ_two, mul_inv_cancel₀ hb_ne]
    · simp [Matrix.mul_apply, H, Hinv, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, H, Hinv, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, H, Hinv, Fin.sum_univ_two]
  have hH : IsUnit H := isUnit_iff_exists_inv.mpr ⟨Hinv, hHHinv⟩
  let g : ℂ⸨X⸩ := a + d + b⁻¹ * LaurentSeries.derivative ℂ b
  let f : ℂ⸨X⸩ := b * c + LaurentSeries.derivative ℂ d - d * a -
    d * (b⁻¹ * LaurentSeries.derivative ℂ b)
  have hK00 : K 0 0 = a := rfl
  have hK01 : K 0 1 = b := rfl
  have hK10 : K 1 0 = c := rfl
  have hK11 : K 1 1 = d := rfl
  have hgauge : gaugeAct K H = mat2 0 f 1 g := by
    rw [gaugeAct_def, Matrix.inv_eq_right_inv hHHinv]
    refine ext_fin_two ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, matDeriv_apply, Fin.sum_univ_two,
        H, Hinv, mat2_00, mat2_01, mat2_10, mat2_11, hK00, hK01, hK10, hK11,
        f, g, derivative_one_eq_zero, map_zero, zero_mul, one_mul, mul_one, zero_add, add_zero,
        mul_zero]
    · calc -(b⁻¹ * d) * b + d = -((b⁻¹ * b) * d) + d := by ring
        _ = 0 := by rw [hb_cancel, one_mul, neg_add_cancel]
    · calc (-(b⁻¹ * d) * a + c) * b + (-(b⁻¹ * d) * b + d) * d +
              (-(b⁻¹ * d) * LaurentSeries.derivative ℂ b + LaurentSeries.derivative ℂ d)
          = -((b⁻¹ * b) * d * a) + b * c + (-((b⁻¹ * b) * d) + d) * d -
              d * (b⁻¹ * LaurentSeries.derivative ℂ b) + LaurentSeries.derivative ℂ d := by ring
        _ = b * c + LaurentSeries.derivative ℂ d - d * a -
              d * (b⁻¹ * LaurentSeries.derivative ℂ b) := by rw [hb_cancel]; ring
    · exact hb_cancel
    · calc b⁻¹ * a * b + b⁻¹ * b * d + b⁻¹ * LaurentSeries.derivative ℂ b
          = (b⁻¹ * b) * a + (b⁻¹ * b) * d + b⁻¹ * LaurentSeries.derivative ℂ b := by ring
        _ = a + d + b⁻¹ * LaurentSeries.derivative ℂ b := by rw [hb_cancel]; ring
  have hdlog : PoleOrderLe 1 (b⁻¹ * LaurentSeries.derivative ℂ b) := by
    let u : ℂ⸨X⸩ := single (2 : ℤ) (1 : ℂ) * b
    have hu_int : IsIntegralSeries u := by
      rw [← poleOrderLe_zero_iff]
      have hb_pole : PoleOrderLe 2 b := by
        rw [show b = single (-2) (1 : ℂ) + k01_rem from hk01]
        exact poleOrderLe_add (poleOrderLe_single (N := 2) (k := -2) le_rfl 1)
          (poleOrderLe_mono (by omega) hk01_rem)
      simpa [u] using poleOrderLe_single_mul (k := 2) (N := 2) hb_pole
    have hu0 : u.coeff 0 ≠ 0 := by simp [u, b, coeff_single_mul, hk01, hk01_rem (-2) (by omega)]
    have huinv_int : IsIntegralSeries u⁻¹ := isIntegralSeries_inv_of_coeff_zero_ne_zero hu_int hu0
    have hb_eq : b = single (-2 : ℤ) (1 : ℂ) * u := by simp [u, ← mul_assoc, single_mul_single]
    have hder : LaurentSeries.derivative ℂ b =
        single (-3 : ℤ) (-2 : ℂ) * u + single (-2 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ u := by
      conv_lhs => rw [hb_eq]; rw [LaurentSeries.derivative_mul]
      rw [show LaurentSeries.derivative ℂ (single (-2 : ℤ) (1 : ℂ)) = single (-3 : ℤ) (-2 : ℂ) by
        simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]]
    have hs_inv : (single (-2 : ℤ) (1 : ℂ))⁻¹ = single (2 : ℤ) (1 : ℂ) :=
      inv_eq_of_mul_eq_one_left (by simp [single_mul_single])
    have hb_inv : b⁻¹ = single (2 : ℤ) (1 : ℂ) * u⁻¹ := by rw [hb_eq, mul_inv, hs_inv]
    have hlog_eq : b⁻¹ * LaurentSeries.derivative ℂ b =
        single (-1 : ℤ) (-2 : ℂ) + u⁻¹ * LaurentSeries.derivative ℂ u := by
      have hu_ne : u ≠ 0 := fun h0 ↦ hu0 (by simp [h0])
      rw [hb_inv, hder, mul_add]; congr 1
      · calc single (2 : ℤ) (1 : ℂ) * u⁻¹ * (single (-3 : ℤ) (-2 : ℂ) * u)
            = (single (2 : ℤ) (1 : ℂ) * single (-3 : ℤ) (-2 : ℂ)) * (u⁻¹ * u) := by ring
          _ = single (-1 : ℤ) (-2 : ℂ) := by
              rw [single_mul_single, one_mul, inv_mul_cancel₀ hu_ne, mul_one]; norm_num
      · calc single (2 : ℤ) (1 : ℂ) * u⁻¹ *
              (single (-2 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ u)
            = (single (2 : ℤ) (1 : ℂ) * single (-2 : ℤ) (1 : ℂ)) *
                (u⁻¹ * LaurentSeries.derivative ℂ u) := by ring
          _ = u⁻¹ * LaurentSeries.derivative ℂ u := by
              rw [single_mul_single, one_mul, add_neg_cancel, single_zero_one, one_mul]
    rw [hlog_eq]; exact poleOrderLe_add (poleOrderLe_single (N := 1) (k := -1) le_rfl _)
      (poleOrderLe_mono (by omega) (poleOrderLe_zero_iff.mpr
        (isIntegralSeries_mul huinv_int (isIntegralSeries_derivative hu_int))))
  have hg_pole : PoleOrderLe 1 g := poleOrderLe_add (poleOrderLe_add hk00 hk11) hdlog
  let f_rem : ℂ⸨X⸩ := (single (-2 : ℤ) (1 : ℂ) * k10_rem + k01_rem * c) +
    LaurentSeries.derivative ℂ d - d * a - d * (b⁻¹ * LaurentSeries.derivative ℂ b)
  have hf_eq : f = single (-3) γ + f_rem := by
    have hprod : b * c = single (-3) γ +
        (single (-2 : ℤ) (1 : ℂ) * k10_rem + k01_rem * c) := by
      dsimp only [b, c]
      rw [hk01, add_mul]; nth_rw 1 [hk10]; rw [mul_add, single_mul_single, one_mul]; ring_nf
    simp only [f, f_rem, hprod]; ring
  have hf_rem_pole : PoleOrderLe 2 f_rem := by
    have hc_pole : PoleOrderLe 1 c := by
      rw [show c = single (-1) γ + k10_rem from hk10]
      exact poleOrderLe_add (poleOrderLe_single (N := 1) (k := -1) le_rfl γ)
        (poleOrderLe_mono (by omega) hk10_rem)
    refine poleOrderLe_sub (poleOrderLe_sub (poleOrderLe_add ?_ (poleOrderLe_derivative hk11))
      (poleOrderLe_mul hk11 hk00)) (poleOrderLe_mul hk11 hdlog)
    exact poleOrderLe_add (by simpa using poleOrderLe_single_mul (k := -2) (N := 0) hk10_rem)
      (poleOrderLe_mul hk01_rem hc_pole)
  exact companion2_obstruction γ f f_rem g hf_eq hf_rem_pole hg_pole
    (hgauge ▸ (formalRegularSingular_gaugeAct K H hH).mpr hreg)

end

end LaurentSeries
