module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
/-! # Archimedean Elliptic-Torus Interlacing Integral for Unitary Discrete Series
Classical elliptic-torus Weyl integral and sign-alternating interlacing theorem for regular
discrete series of codimension-one unitary pairs $U(p_1, q_1) \times U(p_0, q_0)$ ($p_0 + q_0 =
d + 2$), following Beuzart-Plessis (2020, Astérisque 418, Thm. 1 and Sec. 12.3--12.5), He (2017),
Gross--Wallach (1996), and Harris (2014). -/
@[expose] public section
namespace RepresentationTheory.RealReductive.ArchimedeanInterlacingSum
/-! ### Signed Harish-Chandra Discrete-Series Parameters -/
/-- Doubled Harish-Chandra weight tuples and block sign vectors on ranks $d + 3$ and $d + 2$. -/
structure DiscreteSeriesPair (d : ℕ) where
  /-- Doubled Harish-Chandra weight vector on the rank-$(d + 3)$ elliptic torus. -/
  lam : Fin (d + 3) → ℤ
  /-- Definite block sign vector ($\pm 1$) on the rank-$(d + 3)$ elliptic torus. -/
  epsLam : Fin (d + 3) → ℤ
  /-- Doubled Harish-Chandra weight vector on the rank-$(d + 2)$ elliptic torus. -/
  mu : Fin (d + 2) → ℤ
  /-- Definite block sign vector ($\pm 1$) on the rank-$(d + 2)$ elliptic torus. -/
  epsMu : Fin (d + 2) → ℤ
private theorem pair_ext {d : ℕ} (P Q : DiscreteSeriesPair d) (hL : P.lam = Q.lam)
    (hEL : P.epsLam = Q.epsLam) (hM : P.mu = Q.mu) (hEM : P.epsMu = Q.epsMu) : P = Q :=
  match P, Q, hL, hEL, hM, hEM with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Number of $+1$ signature entries $p_1$ in $U(p_1, q_1)$. -/
def posCountLam {d : ℕ} (P : DiscreteSeriesPair d) : ℕ := (Finset.univ.filter (P.epsLam · = 1)).card
/-- Number of $-1$ signature entries $q_1$ in $U(p_1, q_1)$. -/
def negCountLam {d} (P : DiscreteSeriesPair d) : ℕ := (Finset.univ.filter (P.epsLam · = -1)).card
/-- Number of $+1$ signature entries $p_0$ in $U(p_0, q_0)$. -/
def posCountMu {d : ℕ} (P : DiscreteSeriesPair d) : ℕ := (Finset.univ.filter (P.epsMu · = 1)).card
/-- Number of $-1$ signature entries $q_0$ in $U(p_0, q_0)$. -/
def negCountMu {d : ℕ} (P : DiscreteSeriesPair d) : ℕ := (Finset.univ.filter (P.epsMu · = -1)).card
/-- Hermitian signature difference $(p_1 - q_1) - (p_0 - q_0)$ of the orthogonal complement line. -/
def lineSign {d : ℕ} (P : DiscreteSeriesPair d) : ℤ := (∑ i, P.epsLam i) - (∑ j, P.epsMu j)
/-- Regularity and half-integral $\rho$-shift parity on ranks $d + 3$ and $d + 2$. -/
def IsRegularWeights {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  StrictAnti P.lam ∧ StrictAnti P.mu ∧ (∀ i, P.lam i % 2 = ((d + 2 : ℕ) : ℤ) % 2) ∧
    (∀ j, P.mu j % 2 = ((d + 1 : ℕ) : ℤ) % 2)
/-- Every torus coordinate carries a definite compact/non-compact block sign in $\{+1, -1\}$. -/
def IsSignedTorus {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  (∀ i, P.epsLam i = 1 ∨ P.epsLam i = -1) ∧ (∀ j, P.epsMu j = 1 ∨ P.epsMu j = -1)
/-- Codimension-one signature law $(p_1, q_1) \in \{(p_0 + 1, q_0), (p_0, q_0 + 1)\}$. -/
def IsCodimOne {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  (posCountLam P = posCountMu P + 1 ∧ negCountLam P = negCountMu P) ∨
    (posCountLam P = posCountMu P ∧ negCountLam P = negCountMu P + 1)
/-- Full admissibility predicate for a regular codimension-one discrete-series pair. -/
def IsAdmissiblePair {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  IsRegularWeights P ∧ IsSignedTorus P ∧ IsCodimOne P
/-- Compact unitary specialization $U(d + 3, 0) \times U(d + 2, 0)$ where $q_1 = q_0 = 0$. -/
def IsCompactPair {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  IsAdmissiblePair P ∧ negCountLam P = 0 ∧ negCountMu P = 0
/-- Classical Gelfand--Tsetlin strict interlacing $\lambda_0 > \mu_0 > \dots > \lambda_{d+2}$. -/
def IsClassicalGT {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  ∀ j : Fin (d + 2), P.mu j < P.lam j.castSucc ∧ P.lam j.succ < P.mu j
/-- Decidability of `IsRegularWeights` on finite integer weight tuples. -/
scoped instance instDecidableIsRegularWeights {d : ℕ} (P : DiscreteSeriesPair d) :
    Decidable (IsRegularWeights P) :=
  decidable_of_iff ((∀ a b, a < b → P.lam b < P.lam a) ∧ (∀ a b, a < b → P.mu b < P.mu a) ∧
      (∀ i, P.lam i % 2 = ((d + 2 : ℕ) : ℤ) % 2) ∧ (∀ j, P.mu j % 2 = ((d + 1 : ℕ) : ℤ) % 2))
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun _ _ h ↦ h1 _ _ h, fun _ _ h ↦ h2 _ _ h, h3, h4⟩,
     fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun _ _ h ↦ h1 h, fun _ _ h ↦ h2 h, h3, h4⟩⟩
/-- Decidability of `IsSignedTorus` on finite integer sign vectors. -/
scoped instance instDecidableIsSignedTorus {d : ℕ} (P : DiscreteSeriesPair d) :
    Decidable (IsSignedTorus P) := inferInstanceAs (Decidable (_ ∧ _))
/-- Decidability of `IsCodimOne` on finite unitary signature counts. -/
scoped instance instDecidableIsCodimOne {d : ℕ} (P : DiscreteSeriesPair d) :
    Decidable (IsCodimOne P) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
/-- Decidability of `IsAdmissiblePair` on discrete-series parameter tuples. -/
scoped instance instDecidableIsAdmissiblePair {d : ℕ} (P : DiscreteSeriesPair d) :
    Decidable (IsAdmissiblePair P) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Decidability of `IsCompactPair` on discrete-series parameter tuples. -/
scoped instance instDecidableIsCompactPair {d : ℕ} (P : DiscreteSeriesPair d) :
    Decidable (IsCompactPair P) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Decidability of `IsClassicalGT` on finite integer weight tuples. -/
scoped instance instDecidableIsClassicalGT {d : ℕ} (P : DiscreteSeriesPair d) :
    Decidable (IsClassicalGT P) := inferInstanceAs (Decidable (∀ _, _ ∧ _))
/-- Opposite $\rho$-shift parities force every $\lambda_i$ to be distinct from every $\mu_j$. -/
theorem lam_ne_mu_of_regular {d : ℕ} {P : DiscreteSeriesPair d} (hReg : IsRegularWeights P)
    (i : Fin (d + 3)) (j : Fin (d + 2)) : P.lam i ≠ P.mu j := by
  have h1 := hReg.2.2.1 i
  have h2 := hReg.2.2.2 j
  omega
private theorem card_and_sum_of_pm {α : Type*} [Fintype α] (g : α → ℤ) {e₀ : ℤ}
    (he₀ : e₀ = 1 ∨ e₀ = -1) (hg : ∀ x, g x = e₀ ∨ g x = -e₀) :
    (Finset.univ.filter fun x ↦ g x = e₀).card +
        (Finset.univ.filter fun x ↦ g x = -e₀).card = Fintype.card α ∧
      (∑ x : α, g x) = ((Finset.univ.filter fun x ↦ g x = e₀).card : ℤ) * e₀ -
        ((Finset.univ.filter fun x ↦ g x = -e₀).card : ℤ) * e₀ := by
  classical
  let sP := Finset.univ.filter fun x : α ↦ g x = e₀
  let sN := Finset.univ.filter fun x : α ↦ g x = -e₀
  have hDisj : Disjoint sP sN := Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hUni : sP ∪ sN = Finset.univ := Finset.ext fun x ↦ by
    simp only [sP, sN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hg x
  refine ⟨by rw [← Finset.card_union_of_disjoint hDisj, hUni, Finset.card_univ], ?_⟩
  conv_lhs => rw [← hUni]
  rw [Finset.sum_union hDisj,
    Finset.sum_congr rfl (s₁ := sP) fun x hx ↦ (Finset.mem_filter.mp hx).2,
    Finset.sum_congr rfl (s₁ := sN) fun x hx ↦ (Finset.mem_filter.mp hx).2]
  simp only [Finset.sum_const, Int.nsmul_eq_mul]
  ring
/-- Positive and negative block counts partition $d + 3$ and $d + 2$. -/
theorem count_sum_of_signed {d : ℕ} {P : DiscreteSeriesPair d} (hSign : IsSignedTorus P) :
    posCountLam P + negCountLam P = d + 3 ∧ posCountMu P + negCountMu P = d + 2 := by
  unfold posCountLam negCountLam posCountMu negCountMu
  exact ⟨by simpa only [Fintype.card_fin] using
      (card_and_sum_of_pm P.epsLam (Or.inl rfl) hSign.1).1,
    by simpa only [Fintype.card_fin] using (card_and_sum_of_pm P.epsMu (Or.inl rfl) hSign.2).1⟩
/-- For a signed torus pair, the sign sums equal $p_1 - q_1$ and $p_0 - q_0$ respectively. -/
theorem sum_eps_of_signed {d : ℕ} {P : DiscreteSeriesPair d} (hSign : IsSignedTorus P) :
    (∑ i : Fin (d + 3), P.epsLam i = (posCountLam P : ℤ) - (negCountLam P : ℤ)) ∧
      (∑ j : Fin (d + 2), P.epsMu j = (posCountMu P : ℤ) - (negCountMu P : ℤ)) := by
  unfold posCountLam negCountLam posCountMu negCountMu
  exact ⟨by simpa only [mul_one] using (card_and_sum_of_pm P.epsLam (Or.inl rfl) hSign.1).2,
    by simpa only [mul_one] using (card_and_sum_of_pm P.epsMu (Or.inl rfl) hSign.2).2⟩
/-- A signed torus pair has codimension-one unitary signatures iff `lineSign P ∈ {1, -1}`. -/
theorem isCodimOne_iff_lineSign {d : ℕ} {P : DiscreteSeriesPair d} (hSign : IsSignedTorus P) :
    IsCodimOne P ↔ lineSign P = 1 ∨ lineSign P = -1 := by
  have hPart := count_sum_of_signed hSign
  have hSum := sum_eps_of_signed hSign
  unfold IsCodimOne lineSign
  rw [hSum.1, hSum.2]
  omega
/-! ### Weyl Numerators, Vandermonde Denominator, and Compact Torus Orthogonality -/
/-- Alternating Weyl numerator on $U(1)^{k+2}$ over permutations $\sigma \in S_{k+2}$. -/
noncomputable def weylNumerator (k : ℕ) (w : Fin (k + 2) → ℤ) (theta : Fin (k + 2) → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (k + 2)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ j : Fin (k + 2), Complex.exp (Complex.I * (w (σ j) : ℂ) * (theta j : ℂ))
/-- Polynomial Weyl denominator $\Delta_{U(k+2)}(e^{i\theta})$ for the staircase shift. -/
noncomputable def weylDenom (k : ℕ) (theta : Fin (k + 2) → ℝ) : ℂ :=
  weylNumerator k (fun i : Fin (k + 2) ↦ ((k + 1 : ℕ) : ℤ) - ((i : ℕ) : ℤ)) theta
/-- Regularity on $U(1)^{k+2}$: distinct eigenangles and no eigenvalue equal to $1$. -/
def IsRegularTorus (k : ℕ) (theta : Fin (k + 2) → ℝ) : Prop :=
  weylDenom k theta ≠ 0 ∧ ∀ j : Fin (k + 2), Complex.exp (Complex.I * (theta j : ℂ)) ≠ 1
/-- Leibniz determinant representation of `weylNumerator`. -/
theorem weylNumerator_eq_det (k : ℕ) (w : Fin (k + 2) → ℤ) (theta : Fin (k + 2) → ℝ) :
    weylNumerator k w theta = (Matrix.of fun i j : Fin (k + 2) ↦
      Complex.exp (Complex.I * (w i : ℂ) * (theta j : ℂ))).det := by
  rw [Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
/-- Weyl skew-symmetry of `weylNumerator` under permutations of the weight tuple. -/
theorem weylNumerator_perm_weights (k : ℕ) (w : Fin (k + 2) → ℤ) (theta : Fin (k + 2) → ℝ)
    (τ : Equiv.Perm (Fin (k + 2))) :
    weylNumerator k (w ∘ τ) theta = ((Equiv.Perm.sign τ : ℤ) : ℂ) * weylNumerator k w theta := by
  rw [weylNumerator_eq_det, weylNumerator_eq_det]
  exact Matrix.det_permute τ (Matrix.of fun i j : Fin (k + 2) ↦
    Complex.exp (Complex.I * (w i : ℂ) * (theta j : ℂ)))
/-- Weyl skew-symmetry of `weylNumerator` under permutations of the torus eigenangles. -/
theorem weylNumerator_perm_angles (k : ℕ) (w : Fin (k + 2) → ℤ) (theta : Fin (k + 2) → ℝ)
    (τ : Equiv.Perm (Fin (k + 2))) :
    weylNumerator k w (theta ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * weylNumerator k w theta := by
  rw [weylNumerator_eq_det, weylNumerator_eq_det]
  have hSub : (Matrix.of fun i j : Fin (k + 2) ↦
      Complex.exp (Complex.I * (w i : ℂ) * ((theta ∘ τ) j : ℂ))) =
      Matrix.transpose ((Matrix.transpose (Matrix.of fun i j : Fin (k + 2) ↦
        Complex.exp (Complex.I * (w i : ℂ) * (theta j : ℂ)))).submatrix τ id) := rfl
  rw [hSub, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
/-- Vandermonde product formula for the unitary Weyl denominator on $U(1)^{k+2}$. -/
theorem weylDenom_eq_vandermonde (k : ℕ) (theta : Fin (k + 2) → ℝ) :
    weylDenom k theta = ∏ i : Fin (k + 2), ∏ j ∈ Finset.Ioi i,
      (Complex.exp (Complex.I * (theta i : ℂ)) - Complex.exp (Complex.I * (theta j : ℂ))) := by
  let z : Fin (k + 2) → ℂ := fun j ↦ Complex.exp (Complex.I * (theta j : ℂ))
  rw [weylDenom, weylNumerator_eq_det]
  have hMat : (Matrix.of fun i j : Fin (k + 2) ↦
      Complex.exp (Complex.I * ((((k + 1 : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℂ) * (theta j : ℂ))) =
      Matrix.transpose ((Matrix.vandermonde fun j : Fin (k + 2) ↦ z j.rev).submatrix
        Fin.revPerm Fin.revPerm) := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Fin.revPerm_apply,
      Matrix.vandermonde_apply, Fin.rev_rev]
    have hi := i.isLt
    have hNat : ((k + 1 : ℕ) : ℤ) - ((i : ℕ) : ℤ) = ((i.rev : ℕ) : ℤ) := by
      rw [Fin.val_rev]
      omega
    rw [hNat, Int.cast_natCast, ← Complex.exp_nat_mul]
    ring_nf
  rw [hMat, Matrix.det_transpose, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde]
  symm
  rw [← Equiv.prod_comp Fin.revPerm (fun i ↦ ∏ j ∈ Finset.Ioi i, (z i - z j))]
  have hRev : (∏ a : Fin (k + 2), ∏ j ∈ Finset.Ioi (Fin.revPerm a), (z (Fin.revPerm a) - z j)) =
      ∏ a : Fin (k + 2), ∏ b ∈ Finset.Iio a, (z a.rev - z b.rev) := Finset.prod_congr rfl fun a _ ↦
    by have hMap : Finset.Ioi a.rev = (Finset.Iio a).map Fin.revPerm.toEmbedding := Finset.ext
         fun x ↦ ⟨fun hx ↦ Finset.mem_map.mpr ⟨x.rev, Finset.mem_Iio.mpr (Fin.rev_lt_rev.mp
           (by simpa only [Fin.rev_rev] using Finset.mem_Ioi.mp hx)), Fin.rev_rev x⟩,
           fun hx ↦ by rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
                       exact Finset.mem_Ioi.mpr (Fin.rev_lt_rev.mpr (Finset.mem_Iio.mp hy))⟩
       simp only [Fin.revPerm_apply, hMap, Finset.prod_map]
       rfl
  rw [hRev]
  exact Finset.prod_comm' (s := Finset.univ) (t := fun a ↦ Finset.Iio a) (t' := Finset.univ)
    (s' := fun b ↦ Finset.Ioi b) fun a b ↦ by simp only [Finset.mem_univ, Finset.mem_Iio,
      Finset.mem_Ioi, true_and, and_true]
/-- Codimension-one torus embedding factorization of the unitary Weyl denominator. -/
theorem weylDenom_snoc_zero (d : ℕ) (theta : Fin (d + 2) → ℝ) :
    weylDenom (d + 1) (Fin.snoc (α := fun _ ↦ ℝ) theta 0) =
      weylDenom d theta * ∏ j : Fin (d + 2), (Complex.exp (Complex.I * (theta j : ℂ)) - 1) := by
  let extTheta : Fin (d + 3) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) theta 0
  change weylDenom (d + 1) extTheta = _
  rw [weylDenom_eq_vandermonde, weylDenom_eq_vandermonde, Fin.prod_univ_castSucc,
    Finset.eq_empty_iff_forall_notMem.mpr (fun j hj ↦ not_lt_of_ge (Fin.le_last j)
      (Finset.mem_Ioi.mp hj)), Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hSplit : Finset.Ioi a.castSucc =
      insert (Fin.last (d + 2)) ((Finset.Ioi a).map Fin.castSuccEmb) := Finset.ext fun j ↦ by
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ (fun b ↦ by simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
      exists_eq_right, Fin.castSucc_ne_last b, false_or]) j
    simp only [true_or, iff_true]
    exact Fin.castSucc_lt_last a
  have hNot : Fin.last (d + 2) ∉ (Finset.Ioi a).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun b _ ↦ Fin.castSucc_ne_last b
  rw [hSplit, Finset.prod_insert hNot, Finset.prod_map]
  simp only [extTheta, Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring
/-- Normalized Haar integral $\frac{1}{2\pi} \int_0^{2\pi} g(\theta)\,d\theta$ on $U(1)$. -/
noncomputable def circleAvg (g : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
private theorem cont_exp_mode (m : ℤ) :
    Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
private theorem exp_mode_mul (a b : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * ((a + b : ℤ) : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_add, Int.cast_add]
  exact congrArg Complex.exp (by ring)
private theorem exp_mode_nat (k : ℕ) (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ^ k =
      Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_nat_mul, Int.cast_natCast]
  exact congrArg Complex.exp (by ring)
private theorem circleAvg_const_mul (c : ℂ) (g : ℝ → ℂ) :
    circleAvg (fun θ ↦ c * g θ) = c * circleAvg g := by
  rw [circleAvg, circleAvg, intervalIntegral.integral_const_mul, mul_left_comm]
private theorem circleAvg_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    circleAvg (fun θ ↦ f θ + g θ) = circleAvg f + circleAvg g := by
  rw [circleAvg, circleAvg, circleAvg, intervalIntegral.integral_add
    (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)), mul_add]
private theorem cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem circleAvg_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    circleAvg (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, circleAvg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [circleAvg, Finset.sum_empty, intervalIntegral.integral_zero, mul_zero]
  | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [circleAvg_add (hf a (Finset.mem_insert_self a t))
        (cont_finset_sum t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
/-- Fourier mode orthogonality on $U(1)$. -/
theorem circleAvg_fourier_mode (m : ℤ) :
    circleAvg (fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte, circleAvg,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  · simp only [hm, ↓reduceIte, circleAvg]
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (m : ℂ)) * (θ : ℂ))) = 0
    have hArg : (Complex.I * (m : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)), hArg,
      Complex.exp_int_mul_two_pi_mul_I m, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div, mul_zero]
/-- Character orthogonality on $U(1)$ for integer Fourier modes. -/
theorem circleAvg_char_orthog (a b : ℤ) :
    circleAvg (fun θ ↦ Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ)))) = if a = b then 1 else 0 := by
  have hFun : (fun θ : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (b : ℂ) * (θ : ℂ)))) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (θ : ℂ)) := funext fun θ ↦ by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    have hNeg : -Complex.I * (b : ℂ) * (θ : ℂ) = Complex.I * ((-b : ℤ) : ℂ) * (θ : ℂ) := by
      rw [Int.cast_neg]
      ring
    rw [hNeg, exp_mode_mul, sub_eq_add_neg]
  rw [hFun, circleAvg_fourier_mode]
  simp only [sub_eq_zero]
/-- Iterated normalized Haar torus integral on $U(1)^{k+2}$. -/
noncomputable def torusAvg : ∀ (k : ℕ), ((Fin (k + 2) → ℝ) → ℂ) → ℂ
  | 0, f => circleAvg fun θ₀ ↦ circleAvg fun θ₁ ↦ f ![θ₀, θ₁]
  | k + 1, f => circleAvg fun θ₀ ↦ torusAvg k fun θTail ↦ f (Fin.cons θ₀ θTail)
private theorem torusAvg_sum_prod :
    ∀ (k : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → Fin (k + 2) → ℝ → ℂ),
      (∀ i ∈ s, ∀ j, Continuous (g i j)) →
      torusAvg k (fun θ ↦ ∑ i ∈ s, c i * ∏ j : Fin (k + 2), g i j (θ j)) =
        ∑ i ∈ s, c i * ∏ j : Fin (k + 2), circleAvg (g i j)
  | 0, _, s, c, g, hg => by
      rw [torusAvg]
      have hIn : ∀ θ₀, circleAvg (fun θ₁ ↦ ∑ i ∈ s, c i * ∏ j : Fin 2, g i j (![θ₀, θ₁] j)) =
          ∑ i ∈ s, (c i * circleAvg (g i 1)) * g i 0 θ₀ := fun θ₀ ↦ by
        simp_rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ← mul_assoc]
        rw [circleAvg_finset_sum s (fun i θ₁ ↦ c i * g i 0 θ₀ * g i 1 θ₁)
          fun i hi ↦ continuous_const.mul (hg i hi 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [circleAvg_const_mul]
        ring
      simp_rw [hIn]
      rw [circleAvg_finset_sum s (fun i θ₀ ↦ c i * circleAvg (g i 1) * g i 0 θ₀)
        fun i hi ↦ continuous_const.mul (hg i hi 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [circleAvg_const_mul, Fin.prod_univ_two]
      ring
  | k + 1, _, s, c, g, hg => by
      rw [torusAvg]
      have hIn : ∀ θ₀, torusAvg k (fun θTail ↦
            ∑ i ∈ s, c i * ∏ j : Fin (k + 3), g i j (Fin.cons (α := fun _ ↦ ℝ) θ₀ θTail j)) =
          ∑ i ∈ s, (c i * ∏ j : Fin (k + 2), circleAvg (g i j.succ)) * g i 0 θ₀ := fun θ₀ ↦ by
        have hStep : (fun θTail : Fin (k + 2) → ℝ ↦
              ∑ i ∈ s, c i * ∏ j : Fin (k + 3), g i j (Fin.cons (α := fun _ ↦ ℝ) θ₀ θTail j)) =
            fun θTail ↦ ∑ i ∈ s, (c i * g i 0 θ₀) * ∏ j : Fin (k + 2), g i j.succ (θTail j) :=
          funext fun θTail ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]
            rfl
        rw [hStep, torusAvg_sum_prod k s (fun i ↦ c i * g i 0 θ₀) (fun i j ↦ g i j.succ)
          fun i hi j ↦ hg i hi j.succ]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hIn]
      rw [circleAvg_finset_sum s
        (fun i θ₀ ↦ (c i * ∏ j : Fin (k + 2), circleAvg (g i j.succ)) * g i 0 θ₀)
        fun i hi ↦ continuous_const.mul (hg i hi 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [circleAvg_const_mul, Fin.prod_univ_succ (n := k + 2)]
      ring
/-- Product Fubini factorization of `torusAvg` on separable continuous functions on $U(1)^{k+2}$. -/
theorem torusAvg_prod (k : ℕ) (g : Fin (k + 2) → ℝ → ℂ) (hg : ∀ j, Continuous (g j)) :
    torusAvg k (fun θ ↦ ∏ j : Fin (k + 2), g j (θ j)) = ∏ j : Fin (k + 2), circleAvg (g j) := by
  simpa only [Finset.sum_singleton, one_mul] using
    torusAvg_sum_prod k ({0} : Finset ℕ) (fun _ ↦ 1) (fun _ ↦ g) fun _ _ ↦ hg
/-- Andréief--Cauchy--Binet identity on $U(1)^{k+2}$ for the torus average of two determinants. -/
theorem torusAvg_det_mul_det (k : ℕ) (φ ψ : Fin (k + 2) → ℝ → ℂ)
    (hφ : ∀ u, Continuous (φ u)) (hψ : ∀ v, Continuous (ψ v)) :
    torusAvg k (fun θ ↦ (Matrix.of fun u j : Fin (k + 2) ↦ φ u (θ j)).det *
        (Matrix.of fun v j : Fin (k + 2) ↦ ψ v (θ j)).det) = ((k + 2).factorial : ℂ) *
        (Matrix.of fun u v : Fin (k + 2) ↦ circleAvg (fun θ ↦ φ u θ * ψ v θ)).det := by
  let cPair : Equiv.Perm (Fin (k + 2)) × Equiv.Perm (Fin (k + 2)) → ℂ :=
    fun p ↦ ((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ)
  have hExpand : (fun θ : Fin (k + 2) → ℝ ↦ (Matrix.of fun u j : Fin (k + 2) ↦ φ u (θ j)).det *
          (Matrix.of fun v j : Fin (k + 2) ↦ ψ v (θ j)).det) = fun θ ↦ ∑ p ∈ Finset.univ, cPair p *
        ∏ j : Fin (k + 2), (φ (p.1 j) (θ j) * ψ (p.2 j) (θ j)) := funext fun θ ↦ by
    rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [cPair, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
    ring
  rw [hExpand, torusAvg_sum_prod k Finset.univ cPair (fun p j t ↦ φ (p.1 j) t * ψ (p.2 j) t)
      fun p _ j ↦ (hφ (p.1 j)).mul (hψ (p.2 j)),
    ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  have hInner : ∀ τ : Equiv.Perm (Fin (k + 2)), (∑ σ : Equiv.Perm (Fin (k + 2)), cPair (σ, τ) *
        ∏ j : Fin (k + 2), circleAvg (fun θ ↦ φ (σ j) θ * ψ (τ j) θ)) =
        (Matrix.of fun u v : Fin (k + 2) ↦ circleAvg (fun θ ↦ φ u θ * ψ v θ)).det := fun τ ↦ by
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ ↦ cPair (σ, τ) * ∏ j : Fin (k + 2), circleAvg (fun θ ↦ φ (σ j) θ * ψ (τ j) θ))]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    change (((Equiv.Perm.sign (π * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ∏ j, circleAvg (fun θ ↦ φ ((π * τ) j) θ * ψ (τ j) θ) =
      Equiv.Perm.sign π • ∏ v, circleAvg (fun θ ↦ φ (π v) θ * ψ v θ)
    have hProd : (∏ j : Fin (k + 2), circleAvg (fun θ ↦ φ ((π * τ) j) θ * ψ (τ j) θ)) =
        ∏ v : Fin (k + 2), circleAvg (fun θ ↦ φ (π v) θ * ψ v θ) :=
      Equiv.prod_comp τ fun v ↦ circleAvg (fun θ ↦ φ (π v) θ * ψ v θ)
    rw [map_mul, Units.val_mul, Int.cast_mul, hProd, Units.smul_def, zsmul_eq_mul,
      mul_assoc ((Equiv.Perm.sign π : ℤ) : ℂ), ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self (Equiv.Perm.sign τ), Units.val_one, Int.cast_one, mul_one]
  simp_rw [hInner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
/-! ### Radial Cauchy Geometric-Series Kernel and Signed Step Residue -/
private theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x
/-- Closed radial Cauchy kernel $(1 - r e^{i\theta})^{-1}$ for $|r| < 1$. -/
noncomputable def radialCauchyKernel (r : ℝ) (θ : ℝ) : ℂ :=
  (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹
/-- Convergent radial geometric-series expansion of `radialCauchyKernel` for $0 \le r < 1$. -/
theorem hasSum_radialCauchyKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun m : ℕ ↦ (r : ℂ) ^ m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
      (radialCauchyKernel r θ) := by
  let ξ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hNorm : ‖ξ‖ < 1 := by
    simp only [ξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_exp_I_mul_real θ, mul_one]
    exact hr1
  have hTerm : (fun m : ℕ ↦ (r : ℂ) ^ m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      fun m : ℕ ↦ ξ ^ m := funext fun m ↦ by
    simp only [ξ, mul_pow, ← Complex.exp_nat_mul]
    ring_nf
  exact hTerm ▸ hasSum_geometric_of_norm_lt_one hNorm
private theorem radialCauchyKernel_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := fun hZero ↦ by
  have hNorm := congrArg norm (sub_eq_zero.mp hZero).symm
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
    norm_exp_I_mul_real θ, mul_one, norm_one] at hNorm
  linarith
private theorem norm_circleAvg_le {g : ℝ → ℂ} {B : ℝ} (hB : ∀ θ, ‖g θ‖ ≤ B) :
    ‖circleAvg g‖ ≤ B := by
  rw [circleAvg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos]
  have hI : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g θ‖ ≤ B * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ hB θ
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hI
  have hMul := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.two_pi_pos.le)
  have hRhs : (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) = B := by field_simp [Real.two_pi_pos.ne']
  exact hRhs ▸ hMul
/-- Exact radial Fourier evaluation of $(1 - r e^{i\theta})^{-1}$ for $0 \le r < 1$. -/
theorem circleAvg_radialCauchy {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℤ) : circleAvg (fun θ ↦
        Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) * radialCauchyKernel r θ) =
      if 0 ≤ m then (r : ℂ) ^ m.toNat else 0 := by
  let target : ℂ := if 0 ≤ m then (r : ℂ) ^ m.toNat else 0
  let lhs : ℂ := circleAvg (fun θ ↦
    Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) * radialCauchyKernel r θ)
  suffices hZero : lhs - target = 0 by exact sub_eq_zero.mp hZero
  have hContK : Continuous (radialCauchyKernel r) := Continuous.inv₀
    (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
    (radialCauchyKernel_ne_zero hr0 hr1)
  have hZPow : ∀ (k : ℕ) (θ : ℝ),
      Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k =
      (r : ℂ) ^ k * Complex.exp (Complex.I * (((k : ℤ) - m : ℤ) : ℂ) * (θ : ℂ)) := fun k θ ↦ by
    rw [mul_pow, exp_mode_nat,
      mul_left_comm (Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ))) ((r : ℂ) ^ k),
      exp_mode_mul, show (-m : ℤ) + (k : ℤ) = (k : ℤ) - m by omega]
  have hBound : ∀ K : ℕ, ‖lhs - target‖ ≤ r ^ (m.natAbs + 1 + K) * (1 - r)⁻¹ := fun K ↦ by
    let N : ℕ := m.natAbs + 1 + K
    let rem : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (((N : ℤ) - m : ℤ) : ℂ) * (θ : ℂ)) *
      radialCauchyKernel r θ
    have hSplit : (fun θ : ℝ ↦
        Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) * radialCauchyKernel r θ) =
        fun (θ : ℝ) ↦ (∑ k ∈ Finset.range N,
          (r : ℂ) ^ k * Complex.exp (Complex.I * (((k : ℤ) - m : ℤ) : ℂ) * (θ : ℂ))) +
          (r : ℂ) ^ N * rem θ := funext fun θ ↦ by
      let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hGeom : (∑ k ∈ Finset.range N, z ^ k) + z ^ N * (1 - z)⁻¹ = (1 - z)⁻¹ := by
        rw [(eq_mul_inv_iff_mul_eq₀ (radialCauchyKernel_ne_zero hr0 hr1 θ)).mpr
          (geom_sum_mul_neg z N)]
        ring
      change Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ)) * (1 - z)⁻¹ = _
      conv_lhs => rw [← hGeom]
      rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ hZPow k θ) ?_
      rw [← mul_assoc, hZPow N θ, mul_assoc]
      rfl
    have hContM : ∀ k ∈ Finset.range N, Continuous (fun θ : ℝ ↦
        (r : ℂ) ^ k * Complex.exp (Complex.I * (((k : ℤ) - m : ℤ) : ℂ) * (θ : ℂ))) :=
      fun k _ ↦ continuous_const.mul (cont_exp_mode ((k : ℤ) - m))
    have hLhsEq : lhs = target + (r : ℂ) ^ N * circleAvg rem := by
      dsimp only [lhs]
      rw [hSplit, circleAvg_add (g := fun θ ↦ (r : ℂ) ^ N * rem θ) (cont_finset_sum _ _ hContM)
        (continuous_const.mul ((cont_exp_mode ((N : ℤ) - m)).mul hContK)),
        circleAvg_const_mul, circleAvg_finset_sum _ _ hContM]
      congr 1
      simp_rw [circleAvg_const_mul, circleAvg_fourier_mode]
      by_cases hm : 0 ≤ m
      · simp only [target, hm, ↓reduceIte]
        rw [Finset.sum_eq_single m.toNat]
        · simp only [show ((m.toNat : ℤ) - m) = 0 by omega, ↓reduceIte, mul_one]
        · exact fun k _ _ ↦ by simp only [show ((k : ℤ) - m) ≠ 0 by omega, ↓reduceIte, mul_zero]
        · exact fun hNot ↦ absurd (Finset.mem_range.mpr (by omega)) hNot
      · simp only [target, hm, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp only [show ((k : ℤ) - m) ≠ 0 by omega, ↓reduceIte, mul_zero]
    rw [hLhsEq, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
    refine mul_le_mul_of_nonneg_left (norm_circleAvg_le fun θ ↦ ?_) (pow_nonneg hr0 N)
    have hArg : Complex.I * (((N : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) =
        Complex.I * ((((N : ℤ) - m) * θ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, hArg, norm_exp_I_mul_real, one_mul, radialCauchyKernel, norm_inv]
    have hTri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      norm_exp_I_mul_real θ, mul_one] at hTri
    exact inv_anti₀ (sub_pos.mpr hr1) hTri
  have hTendsto : Filter.Tendsto (fun K : ℕ ↦ r ^ (m.natAbs + 1 + K) * (1 - r)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul, Function.comp_def, Nat.add_comm _ (m.natAbs + 1)] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        (Filter.tendsto_add_atTop_nat (m.natAbs + 1))).mul_const (1 - r)⁻¹
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hTendsto hBound) (norm_nonneg _))
/-- Single-variable signed Harish-Chandra step residue on a block with signs $(e_a, e_b)$. -/
def stepSignIntegral (a b : ℤ) (ea eb : ℤ) : ℤ := if ea = 1 ∧ eb = 1 then if b < a then 1 else 0
  else if ea = -1 ∧ eb = -1 then if a ≤ b then -1 else 0 else 0
/-- Evaluation of `stepSignIntegral` on the positive-definite $(+1, +1)$ block. -/
@[scoped simp] theorem stepSignIntegral_pos_apply (a b : ℤ) :
    stepSignIntegral a b 1 1 = if b < a then 1 else 0 := rfl
/-- Evaluation of `stepSignIntegral` on the negative-definite $(-1, -1)$ block. -/
@[scoped simp] theorem stepSignIntegral_neg_apply (a b : ℤ) :
    stepSignIntegral a b (-1) (-1) = if a ≤ b then -1 else 0 := rfl
private theorem tendsto_const_mul_cpow (c : ℂ) (k : ℕ) :
    Filter.Tendsto (fun r : ℝ ↦ c * (r : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds c) := by
  have hCont : Continuous (fun r : ℝ ↦ c * (r : ℂ) ^ k) :=
    continuous_const.mul (Complex.continuous_ofReal.pow k)
  simpa only [Complex.ofReal_one, one_pow, mul_one] using
    (hCont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
private theorem mem_Ioo_nhdsLT : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
  mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
/-- Radial limit $r \to 1^-$ of the interior Cauchy contour integral. -/
theorem tendsto_radial_step_pos (a b : ℤ) : Filter.Tendsto (fun r : ℝ ↦ circleAvg (fun θ ↦
      Complex.exp (Complex.I * ((b + 1 - a : ℤ) : ℂ) * (θ : ℂ)) * radialCauchyKernel r θ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (stepSignIntegral a b 1 1 : ℂ)) := by
  refine Filter.Tendsto.congr'
    (f₁ := fun r : ℝ ↦ if b < a then (1 : ℂ) * (r : ℂ) ^ (a - b - 1).toNat else 0) ?_ ?_
  · filter_upwards [mem_Ioo_nhdsLT] with r hr
    symm
    rw [show (b + 1 - a : ℤ) = -(a - b - 1) by omega, circleAvg_radialCauchy hr.1.le hr.2]
    by_cases hlt : b < a
    · simp only [show 0 ≤ a - b - 1 by omega, hlt, ↓reduceIte, one_mul]
    · simp only [show ¬ (0 ≤ a - b - 1) by omega, hlt, ↓reduceIte]
  · rw [stepSignIntegral_pos_apply]
    by_cases hlt : b < a
    · simpa only [hlt, ↓reduceIte, Int.cast_one] using tendsto_const_mul_cpow 1 (a - b - 1).toNat
    · simp only [hlt, ↓reduceIte, Int.cast_zero]
      exact tendsto_const_nhds
/-- Radial limit $r \to 1^-$ of the exterior Cauchy contour integral. -/
theorem tendsto_radial_step_neg (a b : ℤ) : Filter.Tendsto (fun r : ℝ ↦ circleAvg (fun θ ↦
      (-(r : ℂ)) * Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (θ : ℂ)) * radialCauchyKernel r θ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (stepSignIntegral a b (-1) (-1) : ℂ)) := by
  refine Filter.Tendsto.congr'
    (f₁ := fun r : ℝ ↦ if a ≤ b then (-1 : ℂ) * (r : ℂ) ^ (b - a + 1).toNat else 0) ?_ ?_
  · filter_upwards [mem_Ioo_nhdsLT] with r hr
    symm
    have hPull : (fun θ : ℝ ↦ (-(r : ℂ)) * Complex.exp (Complex.I * ((a - b : ℤ) : ℂ) * (θ : ℂ)) *
          radialCauchyKernel r θ) = fun θ : ℝ ↦ (-(r : ℂ)) *
        (Complex.exp (Complex.I * ((-(b - a) : ℤ) : ℂ) * (θ : ℂ)) * radialCauchyKernel r θ) :=
      funext fun θ ↦ by rw [show (a - b : ℤ) = -(b - a) by omega, mul_assoc]
    rw [hPull, circleAvg_const_mul, circleAvg_radialCauchy hr.1.le hr.2]
    by_cases hle : a ≤ b
    · simp only [show 0 ≤ b - a by omega, hle, ↓reduceIte,
        show (b - a + 1).toNat = (b - a).toNat + 1 by omega, pow_succ]
      ring
    · simp only [show ¬ (0 ≤ b - a) by omega, hle, ↓reduceIte, mul_zero]
  · rw [stepSignIntegral_neg_apply]
    by_cases hle : a ≤ b
    · simpa only [hle, ↓reduceIte, Int.cast_neg, Int.cast_one] using
        tendsto_const_mul_cpow (-1) (b - a + 1).toNat
    · simp only [hle, ↓reduceIte, Int.cast_zero]
      exact tendsto_const_nhds
/-- Cauchy residue jump across $|z| = 1$ between positive and negative radial limits. -/
theorem stepSignIntegral_jump (a b : ℤ) :
    stepSignIntegral a b 1 1 - stepSignIntegral a b (-1) (-1) = 1 := by
  rw [stepSignIntegral_pos_apply, stepSignIntegral_neg_apply]
  omega
/-- Both radial signs $e \in \{+1, -1\}$ yield the exact same adjacent-weight step difference. -/
theorem stepSignIntegral_diff_eq (a₁ a₂ b e : ℤ) (he : e = 1 ∨ e = -1) :
    stepSignIntegral a₁ b e e - stepSignIntegral a₂ b e e =
      (if b < a₁ then 1 else 0) - (if b < a₂ then 1 else 0) := by
  rcases he with rfl | rfl
  · rfl
  · rw [stepSignIntegral_neg_apply, stepSignIntegral_neg_apply]
    omega
/-! ### Merged Sign Strata and Cauchy--Binet Weyl Integral Reduction -/
/-- Combined Harish-Chandra weight map on $\mathrm{Fin}(d + 3) \oplus \mathrm{Fin}(d + 2)$. -/
def mergedWeight {d : ℕ} (P : DiscreteSeriesPair d) : Fin (d + 3) ⊕ Fin (d + 2) → ℤ
  | Sum.inl i => P.lam i
  | Sum.inr j => P.mu j
/-- Normalized GGP sign map $+\varepsilon_\lambda$ and $-\varepsilon_\mu$ on merged indices. -/
def mergedNormSign {d : ℕ} (P : DiscreteSeriesPair d) : Fin (d + 3) ⊕ Fin (d + 2) → ℤ
  | Sum.inl i => P.epsLam i
  | Sum.inr j => -P.epsMu j
/-- Strictly decreasing enumeration of the $(d + 3)$-element positive normalized sign stratum. -/
def posStratum {d : ℕ} (P : DiscreteSeriesPair d) (u : Fin (d + 3)) : ℤ :=
  let s := (Finset.univ.filter fun x ↦ mergedNormSign P x = lineSign P).image (mergedWeight P)
  if h : s.card = d + 3 then s.orderEmbOfFin h u.rev else 0
/-- Strictly decreasing enumeration of the $(d + 2)$-element negative normalized sign stratum. -/
def negStratum {d : ℕ} (P : DiscreteSeriesPair d) (v : Fin (d + 2)) : ℤ :=
  let s := (Finset.univ.filter fun x ↦ mergedNormSign P x = -lineSign P).image (mergedWeight P)
  if h : s.card = d + 2 then s.orderEmbOfFin h v.rev else 0
/-- The $(d + 2) \times (d + 2)$ Cauchy--He--Beuzart-Plessis step-difference matrix. -/
def interlacingMat {d : ℕ} (P : DiscreteSeriesPair d) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
  Matrix.of fun u v ↦
    stepSignIntegral (posStratum P u.castSucc) (negStratum P v) (lineSign P) (lineSign P) -
      stepSignIntegral (posStratum P u.succ) (negStratum P v) (lineSign P) (lineSign P)
/-- Closed combinatorial geometric multiplicity $\det(\mathrm{interlacingMat}(P))$. -/
def geomMultiplicity {d : ℕ} (P : DiscreteSeriesPair d) : ℤ := (interlacingMat P).det
/-- Finite Fourier polynomial $\sum_{s = a_2}^{a_1 - 1} e^{is\theta}$ for $a_2 \le a_1$. -/
noncomputable def intervalSumMode (a₁ a₂ : ℤ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (a₁ - a₂).toNat, Complex.exp (Complex.I * ((a₂ + (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))
/-- Normalized $(d + 2)$-torus Weyl integral of the reduced Harish-Chandra character kernel. -/
noncomputable def torusWeylMult {d : ℕ} (P : DiscreteSeriesPair d) : ℂ :=
  (((d + 2).factorial : ℂ))⁻¹ * torusAvg d (fun θ ↦ (Matrix.of fun u k : Fin (d + 2) ↦
      intervalSumMode (posStratum P u.castSucc) (posStratum P u.succ) (θ k)).det *
    star (weylNumerator d (negStratum P) θ))
private def posFinset {d : ℕ} (P : DiscreteSeriesPair d) : Finset ℤ :=
  (Finset.univ.filter fun x ↦ mergedNormSign P x = lineSign P).image (mergedWeight P)
private def negFinset {d : ℕ} (P : DiscreteSeriesPair d) : Finset ℤ :=
  (Finset.univ.filter fun x ↦ mergedNormSign P x = -lineSign P).image (mergedWeight P)
private theorem revEmb_eq_of_strictAnti {m : ℕ} {s : Finset ℤ} (hs : s.card = m) {f : Fin m → ℤ}
    (hMem : ∀ i, f i ∈ s) (hAnti : StrictAnti f) (i : Fin m) : s.orderEmbOfFin hs i.rev = f i := by
  have hU := Finset.orderEmbOfFin_unique hs (fun k ↦ hMem k.rev)
    (fun a b hab ↦ hAnti (Fin.rev_lt_rev.mpr hab))
  simpa only [Fin.rev_rev] using (congrFun hU i.rev).symm
private theorem mergedWeight_injective {d : ℕ} {P : DiscreteSeriesPair d}
    (hReg : IsRegularWeights P) : Function.Injective (mergedWeight P) := fun x y hxy ↦ by
  cases x with
  | inl i₁ =>
      cases y with
      | inl i₂ => exact congrArg Sum.inl (hReg.1.injective hxy)
      | inr j₂ => exact absurd hxy (lam_ne_mu_of_regular hReg i₁ j₂)
  | inr j₁ =>
      cases y with
      | inl i₂ => exact absurd hxy.symm (lam_ne_mu_of_regular hReg i₂ j₁)
      | inr j₂ => exact congrArg Sum.inr (hReg.2.1.injective hxy)
private theorem mergedNormSign_unit {d : ℕ} {P : DiscreteSeriesPair d} (hSign : IsSignedTorus P)
    (x : Fin (d + 3) ⊕ Fin (d + 2)) : mergedNormSign P x = 1 ∨ mergedNormSign P x = -1 := by
  cases x with
  | inl i => exact hSign.1 i
  | inr j =>
      have h := hSign.2 j
      simp only [mergedNormSign]
      omega
private theorem strata_cards_of_admissible {d : ℕ} {P : DiscreteSeriesPair d}
    (hP : IsAdmissiblePair P) : (posFinset P).card = d + 3 ∧ (negFinset P).card = d + 2 := by
  have hLine := (isCodimOne_iff_lineSign hP.2.1).mp hP.2.2
  let cP := (Finset.univ.filter fun x ↦ mergedNormSign P x = lineSign P).card
  let cN := (Finset.univ.filter fun x ↦ mergedNormSign P x = -lineSign P).card
  have hPM : cP + cN = (d + 3) + (d + 2) ∧ lineSign P = (cP : ℤ) * lineSign P -
      (cN : ℤ) * lineSign P := by
    have hRaw := card_and_sum_of_pm (mergedNormSign P) hLine fun x ↦ by
      have hU := mergedNormSign_unit hP.2.1 x
      omega
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.sum_sum_type] at hRaw
    simp only [mergedNormSign, Finset.sum_neg_distrib] at hRaw
    exact hRaw
  have hCN : cP = d + 3 ∧ cN = d + 2 := by
    rcases hLine with hL | hL
    · rw [hL] at hPM
      omega
    · rw [hL] at hPM
      omega
  unfold posFinset negFinset
  rw [Finset.card_image_of_injective _ (mergedWeight_injective hP.1),
    Finset.card_image_of_injective _ (mergedWeight_injective hP.1)]
  exact hCN
private theorem posStratum_eq_emb {d : ℕ} {P : DiscreteSeriesPair d}
    (hCard : (posFinset P).card = d + 3) (u : Fin (d + 3)) :
    posStratum P u = (posFinset P).orderEmbOfFin hCard u.rev := by
  change (if h : (posFinset P).card = d + 3 then (posFinset P).orderEmbOfFin h u.rev else 0) = _
  simp only [hCard, ↓reduceDIte]
private theorem negStratum_eq_emb {d : ℕ} {P : DiscreteSeriesPair d}
    (hCard : (negFinset P).card = d + 2) (v : Fin (d + 2)) :
    negStratum P v = (negFinset P).orderEmbOfFin hCard v.rev := by
  change (if h : (negFinset P).card = d + 2 then (negFinset P).orderEmbOfFin h v.rev else 0) = _
  simp only [hCard, ↓reduceDIte]
private theorem posStratum_strictAnti {d : ℕ} {P : DiscreteSeriesPair d}
    (hP : IsAdmissiblePair P) : StrictAnti (posStratum P) := fun u₁ u₂ hu ↦ by
  have hCard := (strata_cards_of_admissible hP).1
  rw [posStratum_eq_emb hCard u₁, posStratum_eq_emb hCard u₂]
  exact ((posFinset P).orderEmbOfFin hCard).strictMono (Fin.rev_lt_rev.mpr hu)
private theorem negStratum_strictAnti {d : ℕ} {P : DiscreteSeriesPair d}
    (hP : IsAdmissiblePair P) : StrictAnti (negStratum P) := fun v₁ v₂ hv ↦ by
  have hCard := (strata_cards_of_admissible hP).2
  rw [negStratum_eq_emb hCard v₁, negStratum_eq_emb hCard v₂]
  exact ((negFinset P).orderEmbOfFin hCard).strictMono (Fin.rev_lt_rev.mpr hv)
private theorem posStratum_mem {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P)
    (u : Fin (d + 3)) : posStratum P u ∈ posFinset P :=
  (posStratum_eq_emb (strata_cards_of_admissible hP).1 u).symm ▸ Finset.orderEmbOfFin_mem _ _ u.rev
private theorem negStratum_mem {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P)
    (v : Fin (d + 2)) : negStratum P v ∈ negFinset P :=
  (negStratum_eq_emb (strata_cards_of_admissible hP).2 v).symm ▸ Finset.orderEmbOfFin_mem _ _ v.rev
private theorem posStratum_ne_negStratum {d : ℕ} {P : DiscreteSeriesPair d}
    (hP : IsAdmissiblePair P) (u : Fin (d + 3)) (v : Fin (d + 2)) :
    posStratum P u ≠ negStratum P v := fun hEq ↦ by
  rcases Finset.mem_image.mp (hEq ▸ posStratum_mem hP u) with ⟨x₁, hx₁, hwx₁⟩
  rcases Finset.mem_image.mp (negStratum_mem hP v) with ⟨x₂, hx₂, hwx₂⟩
  cases mergedWeight_injective hP.1 (hwx₁.trans hwx₂.symm)
  have hs1 := (Finset.mem_filter.mp hx₁).2
  have hs2 := (Finset.mem_filter.mp hx₂).2
  have hLine := (isCodimOne_iff_lineSign hP.2.1).mp hP.2.2
  omega
private theorem exp_sub_eq_mul_intervalSumMode {a₁ a₂ : ℤ} (ha : a₂ ≤ a₁) (θ : ℝ) :
    Complex.exp (Complex.I * (a₁ : ℂ) * (θ : ℂ)) - Complex.exp (Complex.I * (a₂ : ℂ) * (θ : ℂ)) =
      (Complex.exp (Complex.I * (θ : ℂ)) - 1) * intervalSumMode a₁ a₂ θ := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hPow : ∀ k : ℕ, Complex.exp (Complex.I * (a₂ : ℂ) * (θ : ℂ)) * z ^ k =
      Complex.exp (Complex.I * ((a₂ + (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun k ↦ by
    rw [exp_mode_nat, exp_mode_mul]
  have hSum : intervalSumMode a₁ a₂ θ =
      Complex.exp (Complex.I * (a₂ : ℂ) * (θ : ℂ)) * ∑ m ∈ Finset.range (a₁ - a₂).toNat, z ^ m := by
    rw [intervalSumMode, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (hPow m).symm
  rw [hSum, mul_left_comm, ← mul_comm (∑ m ∈ Finset.range (a₁ - a₂).toNat, z ^ m),
    geom_sum_mul z (a₁ - a₂).toNat, mul_sub, mul_one, hPow (a₁ - a₂).toNat,
    show a₂ + ((a₁ - a₂).toNat : ℤ) = a₁ by omega]
private theorem upper_bidiag_det_one (m : ℕ) : (Matrix.of fun i j : Fin (m + 1) ↦
      if i = j then (1 : ℂ) else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0).det = 1 := by
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
    if i = j then 1 else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0
  change E.det = 1
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
  · simp only [E, Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.of_apply,
      ↓reduceIte, Finset.prod_const_one]
  · intro σ _ hσNe
    suffices hZ : (∏ i : Fin (m + 1), E (σ i) i) = 0 by rw [hZ, smul_zero]
    by_contra hNZ
    have hLe : ∀ i : Fin (m + 1), (σ i : ℕ) ≤ (i : ℕ) := fun i ↦ by
      by_contra hGt
      push Not at hGt
      exact hNZ (Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp only [E, Matrix.of_apply, Fin.ne_of_gt hGt, show (σ i : ℕ) + 1 ≠ (i : ℕ) by omega,
          ↓reduceIte]))
    have hAll := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hLe i).mp
      (Equiv.sum_comp σ (fun i : Fin (m + 1) ↦ (i : ℕ)))
    exact hσNe (Equiv.ext fun i ↦ Fin.ext (hAll i (Finset.mem_univ i)))
  · exact fun hNot ↦ absurd (Finset.mem_univ 1) hNot
private theorem weylNumerator_snoc_zero {d : ℕ} (a : Fin (d + 3) → ℤ)
    (ha : ∀ u : Fin (d + 2), a u.succ ≤ a u.castSucc) (θ : Fin (d + 2) → ℝ) :
    weylNumerator (d + 1) a (Fin.snoc (α := fun _ ↦ ℝ) θ 0) =
      (∏ k : Fin (d + 2), (Complex.exp (Complex.I * (θ k : ℂ)) - 1)) *
        (Matrix.of fun u k : Fin (d + 2) ↦
          intervalSumMode (a u.castSucc) (a u.succ) (θ k)).det := by
  let extθ : Fin (d + 3) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) θ 0
  let M : Matrix (Fin (d + 3)) (Fin (d + 3)) ℂ := Matrix.of fun i j ↦
    Complex.exp (Complex.I * (a i : ℂ) * (extθ j : ℂ))
  let E : Matrix (Fin (d + 3)) (Fin (d + 3)) ℂ := Matrix.of fun i j ↦
    if i = j then 1 else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0
  change weylNumerator (d + 1) a extθ = _
  rw [weylNumerator_eq_det]
  change M.det = _
  have hDetEM : M.det = (E * M).det := by rw [Matrix.det_mul, upper_bidiag_det_one (d + 2), one_mul]
  have hEM_cast : ∀ (u : Fin (d + 2)) (k : Fin (d + 3)),
      (E * M) u.castSucc k = M u.castSucc k - M u.succ k := fun u k ↦ by
    rw [Matrix.mul_apply]
    have hNe : u.castSucc ≠ u.succ := Fin.ne_of_lt u.castSucc_lt_succ
    have hPair : (∑ j : Fin (d + 3), E u.castSucc j * M j k) =
        ∑ j ∈ ({u.castSucc, u.succ} : Finset (Fin (d + 3))), E u.castSucc j * M j k :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hjNot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjNot
        have h2 : (u.castSucc : ℕ) + 1 ≠ (j : ℕ) := fun hEq ↦
          hjNot.2 (Fin.ext (by simpa only [Fin.val_succ, Fin.val_castSucc] using hEq.symm))
        simp only [E, Matrix.of_apply, ne_comm.mp hjNot.1, h2, ↓reduceIte, zero_mul]).symm
    rw [hPair, Finset.sum_pair hNe]
    simp only [E, Matrix.of_apply, ↓reduceIte, hNe, Fin.val_castSucc, Fin.val_succ, one_mul,
      neg_one_mul, sub_eq_add_neg]
  have hEM_last : (E * M) (Fin.last (d + 2)) (Fin.last (d + 2)) = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last (d + 2))]
    · simp only [E, M, extθ, Matrix.of_apply, ↓reduceIte, Fin.snoc_last, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one]
    · intro j _ hjNe
      have hjLt := j.isLt
      simp only [E, Matrix.of_apply, hjNe.symm, Fin.val_last, show d + 2 + 1 ≠ (j : ℕ) by omega,
        ↓reduceIte, zero_mul]
    · exact fun hNot ↦ absurd (Finset.mem_univ _) hNot
  rw [hDetEM, Matrix.det_succ_column (E * M) (Fin.last (d + 2)),
    Finset.sum_eq_single (Fin.last (d + 2))]
  · have hEv : (-1 : ℂ) ^ ((Fin.last (d + 2) : ℕ) + (Fin.last (d + 2) : ℕ)) = 1 :=
      Even.neg_one_pow ⟨d + 2, rfl⟩
    rw [hEM_last, mul_one, hEv, one_mul, Fin.succAbove_last]
    have hSubEq : (E * M).submatrix Fin.castSucc Fin.castSucc = Matrix.of fun u k : Fin (d + 2) ↦
        (Complex.exp (Complex.I * (θ k : ℂ)) - 1) *
          intervalSumMode (a u.castSucc) (a u.succ) (θ k) := Matrix.ext fun u k ↦ by
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hEM_cast u k.castSucc, M, extθ,
        Fin.snoc_castSucc]
      exact exp_sub_eq_mul_intervalSumMode (ha u) (θ k)
    rw [hSubEq]
    exact Matrix.det_mul_row _ _
  · intro i _ hiNe
    rcases Fin.exists_castSucc_eq.mpr hiNe with ⟨u, rfl⟩
    simp only [hEM_cast u (Fin.last (d + 2)), M, extθ, Matrix.of_apply, Fin.snoc_last,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_mul]
  · exact fun hNot ↦ absurd (Finset.mem_univ _) hNot
/-- Squared Weyl denominator cancellation on regular points of $U(1)^{d+2}$. -/
theorem regular_torus_integrand_eq {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P)
    {θ : Fin (d + 2) → ℝ} (hReg : IsRegularTorus d θ) : (Complex.normSq (weylDenom d θ) : ℂ) *
        (weylNumerator (d + 1) (posStratum P) (Fin.snoc (α := fun _ ↦ ℝ) θ 0) /
          weylDenom (d + 1) (Fin.snoc (α := fun _ ↦ ℝ) θ 0)) *
        star (weylNumerator d (negStratum P) θ / weylDenom d θ) =
      (Matrix.of fun u k : Fin (d + 2) ↦
        intervalSumMode (posStratum P u.castSucc) (posStratum P u.succ) (θ k)).det *
      star (weylNumerator d (negStratum P) θ) := by
  rw [weylNumerator_snoc_zero (posStratum P) (fun u ↦ (posStratum_strictAnti hP
    u.castSucc_lt_succ).le) θ, weylDenom_snoc_zero d θ]
  have hProdNe : (∏ j : Fin (d + 2), (Complex.exp (Complex.I * (θ j : ℂ)) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hReg.2 j)
  have hDenNe : weylDenom d θ ≠ 0 := hReg.1
  have hConjNe : star (weylDenom d θ) ≠ 0 := star_ne_zero.mpr hDenNe
  have hNS : (Complex.normSq (weylDenom d θ) : ℂ) = weylDenom d θ * star (weylDenom d θ) := by
    rw [Complex.star_def]
    exact (Complex.mul_conj (weylDenom d θ)).symm
  rw [hNS, star_div₀]
  field_simp [hDenNe, hConjNe, hProdNe]
/-- The $(d + 2)$-torus Weyl character integral equals `geomMultiplicity P` for admissible pairs. -/
theorem torusWeylMult_eq_geomMult {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P) :
    torusWeylMult P = (geomMultiplicity P : ℂ) := by
  have hAnti := posStratum_strictAnti hP
  have hLine := (isCodimOne_iff_lineSign hP.2.1).mp hP.2.2
  have hStarDet : ∀ θ : Fin (d + 2) → ℝ, star (weylNumerator d (negStratum P) θ) =
      (Matrix.of fun v k : Fin (d + 2) ↦
        Complex.exp (Complex.I * ((-negStratum P v : ℤ) : ℂ) * (θ k : ℂ))).det := fun θ ↦ by
    rw [weylNumerator_eq_det, Complex.star_def, RingHom.map_det (starRingEnd ℂ)]
    refine congrArg Matrix.det (Matrix.ext fun v k ↦ ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← Complex.exp_conj,
      map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
    exact congrArg Complex.exp (by ring)
  unfold torusWeylMult geomMultiplicity
  simp_rw [hStarDet]
  rw [torusAvg_det_mul_det d
      (fun u t ↦ intervalSumMode (posStratum P u.castSucc) (posStratum P u.succ) t)
      (fun v t ↦ Complex.exp (Complex.I * ((-negStratum P v : ℤ) : ℂ) * (t : ℂ)))
      (fun _ ↦ cont_finset_sum _ _ fun _ _ ↦ cont_exp_mode _) (fun _ ↦ cont_exp_mode _),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 2))),
    show ((interlacingMat P).det : ℂ) = ((Int.castRingHom ℂ).mapMatrix (interlacingMat P)).det by
      simpa only [eq_intCast] using RingHom.map_det (Int.castRingHom ℂ) (interlacingMat P)]
  refine congrArg Matrix.det (Matrix.ext fun u v ↦ ?_)
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, interlacingMat]
  rw [stepSignIntegral_diff_eq _ _ _ _ hLine]
  unfold intervalSumMode
  simp_rw [Finset.sum_mul, exp_mode_mul, ← sub_eq_add_neg]
  rw [circleAvg_finset_sum _ _ fun _ _ ↦ cont_exp_mode _]
  simp_rw [circleAvg_fourier_mode, sub_eq_zero]
  have hLe : posStratum P u.succ ≤ posStratum P u.castSucc := (hAnti u.castSucc_lt_succ).le
  by_cases hIn : posStratum P u.succ ≤ negStratum P v ∧ negStratum P v < posStratum P u.castSucc
  · simp only [hIn.2, show ¬ (negStratum P v < posStratum P u.succ) by omega, ↓reduceIte, sub_zero,
      Int.cast_one]
    rw [Finset.sum_eq_single (negStratum P v - posStratum P u.succ).toNat]
    · simp only [show posStratum P u.succ +
        (((negStratum P v - posStratum P u.succ).toNat : ℕ) : ℤ) = negStratum P v by omega,
        ↓reduceIte]
    · exact fun m _ _ ↦ by
        simp only [show posStratum P u.succ + (m : ℤ) ≠ negStratum P v by omega, ↓reduceIte]
    · exact fun hNot ↦ absurd (Finset.mem_range.mpr (by omega)) hNot
  · rw [show (if negStratum P v < posStratum P u.castSucc then (1 : ℤ) else 0) -
        (if negStratum P v < posStratum P u.succ then 1 else 0) = 0 by omega, Int.cast_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    simp only [show posStratum P u.succ + (m : ℤ) ≠ negStratum P v by omega, ↓reduceIte]
/-! ### Gan--Gross--Prasad Sign-Alternating Interlacing and Vogan Packet Uniqueness -/
/-- Gan--Gross--Prasad sign-alternating interlacing of the normalized Harish-Chandra strata. -/
def IsGGPInterlaced {d : ℕ} (P : DiscreteSeriesPair d) : Prop :=
  IsAdmissiblePair P ∧ ∀ v : Fin (d + 2),
    posStratum P v.succ < negStratum P v ∧ negStratum P v < posStratum P v.castSucc
private theorem interlacingMat_entry {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P)
    (u v : Fin (d + 2)) : interlacingMat P u v =
      if posStratum P u.succ < negStratum P v ∧ negStratum P v < posStratum P u.castSucc
      then 1 else 0 := by
  have hLine := (isCodimOne_iff_lineSign hP.2.1).mp hP.2.2
  have hLt := posStratum_strictAnti hP u.castSucc_lt_succ
  have hNe := posStratum_ne_negStratum hP u.succ v
  change stepSignIntegral (posStratum P u.castSucc) (negStratum P v) (lineSign P) (lineSign P) -
    stepSignIntegral (posStratum P u.succ) (negStratum P v) (lineSign P) (lineSign P) = _
  rw [stepSignIntegral_diff_eq _ _ _ _ hLine]
  by_cases hIn : posStratum P u.succ < negStratum P v ∧ negStratum P v < posStratum P u.castSucc
  · simp only [hIn, and_self, ↓reduceIte]
    omega
  · simp only [hIn, ↓reduceIte]
    omega
private theorem interlacingMat_det_eq_diag {d : ℕ} {P : DiscreteSeriesPair d}
    (hP : IsAdmissiblePair P) : geomMultiplicity P = ∏ v : Fin (d + 2), interlacingMat P v v := by
  rw [geomMultiplicity, Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (d + 2)))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
  · intro σ _ hσNe
    suffices hZ : (∏ v : Fin (d + 2), interlacingMat P (σ v) v) = 0 by rw [hZ, smul_zero]
    by_contra hNZ
    have hIn : ∀ v : Fin (d + 2), posStratum P (σ v).succ < negStratum P v ∧
        negStratum P v < posStratum P (σ v).castSucc := fun v ↦ by
      have hvNZ : interlacingMat P (σ v) v ≠ 0 :=
        fun h0 ↦ hNZ (Finset.prod_eq_zero (Finset.mem_univ v) h0)
      rw [interlacingMat_entry hP] at hvNZ
      by_contra hNot
      simp only [hNot, ↓reduceIte, ne_eq, not_true_eq_false] at hvNZ
    have hMono : StrictMono σ := fun v₁ v₂ hv ↦ by
      by_contra hNotLt
      have hLtσ : σ v₂ < σ v₁ :=
        lt_of_le_of_ne (le_of_not_gt hNotLt) fun hEq ↦ hv.ne' (σ.injective hEq)
      have hAntiLe := (posStratum_strictAnti hP).antitone
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hLtσ) : (σ v₂).succ ≤ (σ v₁).castSucc)
      have hBv := negStratum_strictAnti hP hv
      have h1 := (hIn v₁).2
      have h2 := (hIn v₂).1
      omega
    have hIdLe : ∀ (k : ℕ) (hk : k < d + 2), k ≤ (σ ⟨k, hk⟩ : ℕ) := by
      intro k
      induction k with
      | zero => exact fun _ ↦ Nat.zero_le _
      | succ m ih =>
          exact fun hm ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
            (hMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
    have hAll := (Finset.sum_eq_sum_iff_of_le fun v _ ↦ hIdLe v.1 v.2).mp
      (Equiv.sum_comp σ (fun v : Fin (d + 2) ↦ (v : ℕ))).symm
    exact hσNe (Equiv.ext fun v ↦ Fin.ext (hAll v (Finset.mem_univ v)).symm)
  · exact fun hNot ↦ absurd (Finset.mem_univ 1) hNot
/-- Exact GGP interlacing characterization: `geomMultiplicity P = 1` iff `IsGGPInterlaced P`. -/
theorem geomMultiplicity_eq_one_iff {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P) :
    geomMultiplicity P = 1 ↔ IsGGPInterlaced P := by
  rw [interlacingMat_det_eq_diag hP, IsGGPInterlaced]
  refine ⟨fun hProd ↦ ⟨hP, fun v ↦ ?_⟩, fun ⟨_, hInt⟩ ↦ Finset.prod_eq_one fun v _ ↦ ?_⟩
  · by_contra hNot
    have hv0 : interlacingMat P v v = 0 := by
      rw [interlacingMat_entry hP]
      simp only [hNot, ↓reduceIte]
    have hZero := Finset.prod_eq_zero (f := fun u ↦ interlacingMat P u u) (Finset.mem_univ v) hv0
    rw [hProd] at hZero
    norm_num at hZero
  · rw [interlacingMat_entry hP]
    simp only [hInt v, and_self, ↓reduceIte]
/-- Binary multiplicity law: every admissible pair satisfies `geomMultiplicity P ∈ {0, 1}`. -/
theorem geomMultiplicity_binary {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P) :
    geomMultiplicity P = 0 ∨ geomMultiplicity P = 1 := by
  by_cases hInt : IsGGPInterlaced P
  · exact Or.inr ((geomMultiplicity_eq_one_iff hP).mpr hInt)
  · refine Or.inl ?_
    rw [interlacingMat_det_eq_diag hP]
    have hNotAll : ¬ ∀ v : Fin (d + 2),
        posStratum P v.succ < negStratum P v ∧ negStratum P v < posStratum P v.castSucc :=
      fun hAll ↦ hInt ⟨hP, hAll⟩
    push Not at hNotAll
    rcases hNotAll with ⟨v, hv⟩
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [interlacingMat_entry hP]
    simp only [show ¬ (posStratum P v.succ < negStratum P v ∧
      negStratum P v < posStratum P v.castSucc) from fun h ↦ not_lt_of_ge (hv h.1) h.2, ↓reduceIte]
/-- Complementary vanishing characterization: `geomMultiplicity P = 0` iff `¬ IsGGPInterlaced P`. -/
theorem geomMultiplicity_eq_zero_iff {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P) :
    geomMultiplicity P = 0 ↔ ¬ IsGGPInterlaced P := by
  rcases geomMultiplicity_binary hP with h0 | h1
  · simp only [h0, true_iff]
    intro hInt
    have h1' := (geomMultiplicity_eq_one_iff hP).mpr hInt
    omega
  · simp only [h1, (geomMultiplicity_eq_one_iff hP).mp h1, not_true_eq_false]
    decide
/-- Signed torus pairs violating `IsCodimOne` have vanishing geometric multiplicity. -/
theorem geomMult_of_not_codimOne {d : ℕ} {P : DiscreteSeriesPair d} (hSign : IsSignedTorus P)
    (hNot : ¬ IsCodimOne P) : geomMultiplicity P = 0 := by
  have hLine : ¬ (lineSign P = 1 ∨ lineSign P = -1) := mt (isCodimOne_iff_lineSign hSign).mpr hNot
  have hPosZero : ∀ u : Fin (d + 3), posStratum P u = 0 := fun u ↦ by
    have hEmp : (Finset.univ.filter fun x ↦ mergedNormSign P x = lineSign P) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have hEq := (Finset.mem_filter.mp hx).2
        have hU := mergedNormSign_unit hSign x
        omega
    unfold posStratum
    simp only [hEmp, Finset.image_empty, Finset.card_empty, show (0 : ℕ) ≠ d + 3 by omega,
      ↓reduceDIte]
  rw [geomMultiplicity, show interlacingMat P = 0 from Matrix.ext fun u v ↦ by
    simp only [interlacingMat, Matrix.of_apply, hPosZero, sub_self, Matrix.zero_apply],
    Matrix.det_zero]
/-- Even-indexed stratum $\{w_0, w_2, \dots, w_{2d+4}\}$ of the sorted merged weight set. -/
def evenWeightSet {d : ℕ} (lam : Fin (d + 3) → ℤ) (mu : Fin (d + 2) → ℤ) : Finset ℤ :=
  let s := Finset.univ.image (Sum.elim lam mu)
  if h : s.card = 2 * d + 5 then Finset.univ.image fun u : Fin (d + 3) ↦
    s.orderEmbOfFin h (⟨2 * u.1, by omega⟩ : Fin (2 * d + 5)).rev else ∅
/-- Canonical alternating $\lambda$-sign vector determined by `(lam, mu)` and `e₀ ∈ {1, -1}`. -/
def canonicalEpsLam {d : ℕ} (lam : Fin (d + 3) → ℤ) (mu : Fin (d + 2) → ℤ) (e₀ : ℤ)
    (i : Fin (d + 3)) : ℤ := if lam i ∈ evenWeightSet lam mu then e₀ else -e₀
/-- Canonical alternating $\mu$-sign vector determined by `(lam, mu)` and `e₀ ∈ {1, -1}`. -/
def canonicalEpsMu {d : ℕ} (lam : Fin (d + 3) → ℤ) (mu : Fin (d + 2) → ℤ) (e₀ : ℤ)
    (j : Fin (d + 2)) : ℤ := if mu j ∈ evenWeightSet lam mu then -e₀ else e₀
private def allFinset {d : ℕ} (P : DiscreteSeriesPair d) : Finset ℤ :=
  Finset.univ.image (mergedWeight P)
private theorem card_allFinset {d : ℕ} {P : DiscreteSeriesPair d} (hReg : IsRegularWeights P) :
    (allFinset P).card = 2 * d + 5 := by
  rw [allFinset, Finset.card_image_of_injective _ (mergedWeight_injective hReg),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega
private def sortedWeight {d : ℕ} {P : DiscreteSeriesPair d} (hReg : IsRegularWeights P)
    (k : Fin (2 * d + 5)) : ℤ := (allFinset P).orderEmbOfFin (card_allFinset hReg) k.rev
private theorem sortedWeight_strictAnti {d : ℕ} {P : DiscreteSeriesPair d}
    (hReg : IsRegularWeights P) : StrictAnti (sortedWeight hReg) := fun _ _ hk ↦
  ((allFinset P).orderEmbOfFin (card_allFinset hReg)).strictMono (Fin.rev_lt_rev.mpr hk)
private theorem evenWeight_strictAnti {d : ℕ} {P : DiscreteSeriesPair d}
    (hReg : IsRegularWeights P) :
    StrictAnti (fun u : Fin (d + 3) ↦ sortedWeight hReg ⟨2 * u.1, by omega⟩) := fun _ _ ha ↦
  sortedWeight_strictAnti hReg (Fin.mk_lt_mk.mpr (Nat.mul_lt_mul_of_pos_left ha two_pos))
private theorem evenWeightSet_eq_image {d : ℕ} {P : DiscreteSeriesPair d}
    (hReg : IsRegularWeights P) : evenWeightSet P.lam P.mu =
      Finset.univ.image fun u : Fin (d + 3) ↦ sortedWeight hReg ⟨2 * u.1, by omega⟩ := by
  have hS : Finset.univ.image (Sum.elim P.lam P.mu) = allFinset P :=
    congrArg (Finset.univ.image ·) (funext fun x ↦ by cases x with | inl _ => rfl | inr _ => rfl)
  unfold evenWeightSet
  simp only [hS, card_allFinset hReg, ↓reduceDIte, sortedWeight]
private theorem card_evenWeightSet {d : ℕ} {P : DiscreteSeriesPair d} (hReg : IsRegularWeights P) :
    (evenWeightSet P.lam P.mu).card = d + 3 := by
  rw [evenWeightSet_eq_image hReg,
    Finset.card_image_of_injective _ (evenWeight_strictAnti hReg).injective,
    Finset.card_univ, Fintype.card_fin]
private theorem strictAnti_of_succ_lt {m : ℕ} {f : Fin (m + 1) → ℤ}
    (hStep : ∀ (a : ℕ) (ha : a + 1 < m + 1), f ⟨a + 1, ha⟩ < f ⟨a, Nat.lt_of_succ_lt ha⟩) :
    StrictAnti f := fun i j hij ↦ by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hij
  have hGen : ∀ (s : ℕ) (hs : i.1 + s + 1 < m + 1), f ⟨i.1 + s + 1, hs⟩ < f i := by
    intro s
    induction s with
    | zero => exact fun hs ↦ by simpa only [Nat.add_zero] using hStep i.1 hs
    | succ r ih => exact fun hs ↦ lt_trans (hStep (i.1 + r + 1) hs) (ih (by omega))
  have hj : j = ⟨i.1 + t + 1, ht ▸ j.2⟩ := Fin.ext (by omega)
  exact hj ▸ hGen t (ht ▸ j.2)
/-- Existence of the canonical GGP sign realization in the Vogan packet of `(lam, mu)`. -/
theorem canonicalPair_interlaced {d : ℕ} {lam : Fin (d + 3) → ℤ} {mu : Fin (d + 2) → ℤ}
    (hLam : StrictAnti lam) (hMu : StrictAnti mu) (hParL : ∀ i, lam i % 2 = ((d + 2 : ℕ) : ℤ) % 2)
    (hParM : ∀ j, mu j % 2 = ((d + 1 : ℕ) : ℤ) % 2) {e₀ : ℤ} (he₀ : e₀ = 1 ∨ e₀ = -1) :
    IsGGPInterlaced ⟨lam, canonicalEpsLam lam mu e₀, mu, canonicalEpsMu lam mu e₀⟩ ∧
      lineSign ⟨lam, canonicalEpsLam lam mu e₀, mu, canonicalEpsMu lam mu e₀⟩ = e₀ := by
  let Q : DiscreteSeriesPair d := ⟨lam, canonicalEpsLam lam mu e₀, mu, canonicalEpsMu lam mu e₀⟩
  have hReg : IsRegularWeights Q := ⟨hLam, hMu, hParL, hParM⟩
  have hNegE : -e₀ = 1 ∨ -e₀ = -1 := by omega
  have hNorm : ∀ x,
      mergedNormSign Q x = if mergedWeight Q x ∈ evenWeightSet lam mu then e₀ else -e₀ := fun x ↦ by
    cases x with
    | inl _ => rfl
    | inr j =>
        dsimp only [mergedNormSign, mergedWeight, Q, canonicalEpsMu]
        by_cases hM : mu j ∈ evenWeightSet lam mu
        · simp only [hM, ↓reduceIte, neg_neg]
        · simp only [hM, ↓reduceIte]
  have hIte : ∀ (P : Prop) [Decidable P], ∀ {a b : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      ((if P then a else b) = 1 ∨ (if P then a else b) = -1) := by
    intro P _ a b ha hb
    split_ifs
    · exact ha
    · exact hb
  have hSign : IsSignedTorus Q := ⟨fun _ ↦ hIte _ he₀ hNegE, fun _ ↦ hIte _ hNegE he₀⟩
  have hFiltImg : (Finset.univ.filter fun x ↦ mergedNormSign Q x = e₀).image (mergedWeight Q) =
      evenWeightSet lam mu := Finset.ext fun z ↦ by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hNorm]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · subst hxz
      by_contra hNot
      simp only [hNot, ↓reduceIte] at hx
      omega
    · have hSub : z ∈ allFinset Q := by
        rw [evenWeightSet_eq_image hReg] at hz
        rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
        exact Finset.orderEmbOfFin_mem (allFinset Q) (card_allFinset hReg) _
      rcases Finset.mem_image.mp hSub with ⟨x, _, hxz⟩
      exact ⟨x, by simp only [hxz, hz, ↓reduceIte], hxz⟩
  have hCardPos : (Finset.univ.filter fun x ↦ mergedNormSign Q x = e₀).card = d + 3 := by
    rw [← Finset.card_image_of_injective _ (mergedWeight_injective hReg), hFiltImg]
    exact card_evenWeightSet hReg
  have hLineEq : lineSign Q = e₀ := by
    have hPM := card_and_sum_of_pm (mergedNormSign Q) he₀ fun x ↦ by
      rw [hNorm]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hCardPos] at hPM
    have hNegC : (Finset.univ.filter fun x ↦ mergedNormSign Q x = -e₀).card = d + 2 := by omega
    have hTot : lineSign Q = ∑ x, mergedNormSign Q x := by
      rw [Fintype.sum_sum_type]
      simp only [mergedNormSign, Finset.sum_neg_distrib]
      rfl
    rw [hTot, hPM.2, hNegC]
    push_cast
    ring
  have hAdm : IsAdmissiblePair Q :=
    ⟨hReg, hSign, (isCodimOne_iff_lineSign hSign).mpr (hLineEq ▸ he₀)⟩
  have hCards := strata_cards_of_admissible hAdm
  have hPosEq : ∀ u : Fin (d + 3), posStratum Q u = sortedWeight hReg ⟨2 * u.1, by omega⟩ :=
    fun u ↦ (posStratum_eq_emb hCards.1 u).trans (revEmb_eq_of_strictAnti
      (f := fun a : Fin (d + 3) ↦ sortedWeight hReg ⟨2 * a.1, by omega⟩) hCards.1
      (fun a ↦ by
        unfold posFinset
        rw [hLineEq, hFiltImg, evenWeightSet_eq_image hReg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (evenWeight_strictAnti hReg) u)
  have hOddAnti : StrictAnti (fun v : Fin (d + 2) ↦ sortedWeight hReg ⟨2 * v.1 + 1, by omega⟩) :=
    fun _ _ hb ↦ sortedWeight_strictAnti hReg
      (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hb two_pos) 1))
  have hNegEq : ∀ v : Fin (d + 2), negStratum Q v = sortedWeight hReg ⟨2 * v.1 + 1, by omega⟩ :=
    fun v ↦ (negStratum_eq_emb hCards.2 v).trans (revEmb_eq_of_strictAnti
      (f := fun b : Fin (d + 2) ↦ sortedWeight hReg ⟨2 * b.1 + 1, by omega⟩) hCards.2
      (fun b ↦ by
        let k : Fin (2 * d + 5) := ⟨2 * b.1 + 1, by omega⟩
        rcases Finset.mem_image.mp
          (Finset.orderEmbOfFin_mem (allFinset Q) (card_allFinset hReg) k.rev) with ⟨x, _, hkx⟩
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, hkx⟩
        have hNotEv : sortedWeight hReg k ∉ evenWeightSet lam mu := by
          rw [evenWeightSet_eq_image hReg]
          rintro hMem
          rcases Finset.mem_image.mp hMem with ⟨a, _, haEq⟩
          have hInj := congrArg Fin.val ((sortedWeight_strictAnti hReg).injective haEq)
          change 2 * a.1 = 2 * b.1 + 1 at hInj
          omega
        rw [hNorm, hLineEq, hkx]
        split_ifs with hC
        · exact absurd hC hNotEv
        · rfl)
      hOddAnti v)
  refine ⟨⟨hAdm, fun v ↦ ?_⟩, hLineEq⟩
  rw [hPosEq v.succ, hNegEq v, hPosEq v.castSucc]
  have hS1 : 2 * v.1 + 1 < 2 * v.succ.1 := Fin.val_succ v ▸ (by omega : 2 * v.1 + 1 < 2 * (v.1 + 1))
  have hS2 : 2 * v.castSucc.1 < 2 * v.1 + 1 := Fin.val_castSucc v ▸ Nat.lt_succ_self (2 * v.1)
  exact ⟨sortedWeight_strictAnti hReg (Fin.mk_lt_mk.mpr hS1),
    sortedWeight_strictAnti hReg (Fin.mk_lt_mk.mpr hS2)⟩
/-- Equivalence between `IsGGPInterlaced P` and the canonical sign law. -/
theorem isGGPInterlaced_iff_signLaw {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P) :
    IsGGPInterlaced P ↔ P.epsLam = canonicalEpsLam P.lam P.mu (lineSign P) ∧
        P.epsMu = canonicalEpsMu P.lam P.mu (lineSign P) := by
  have hLine := (isCodimOne_iff_lineSign hP.2.1).mp hP.2.2
  refine ⟨fun ⟨_, hInt⟩ ↦ ?_, fun ⟨hEL, hEM⟩ ↦ ?_⟩
  · let alt : Fin (2 * d + 5) → ℤ := fun k ↦
      if hk : k.1 % 2 = 0 then posStratum P ⟨k.1 / 2, by omega⟩
      else negStratum P ⟨k.1 / 2, by omega⟩
    have hAltMem : ∀ k, alt k ∈ allFinset P := fun k ↦ by
      dsimp only [alt]
      split_ifs with hk
      · rcases Finset.mem_image.mp (posStratum_mem hP ⟨k.1 / 2, by omega⟩) with ⟨x, _, hx⟩
        exact hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
      · rcases Finset.mem_image.mp (negStratum_mem hP ⟨k.1 / 2, by omega⟩) with ⟨x, _, hx⟩
        exact hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hAltAnti : StrictAnti alt := strictAnti_of_succ_lt fun a ha ↦ by
      dsimp only [alt]
      let v : Fin (d + 2) := ⟨a / 2, by omega⟩
      by_cases hEv : a % 2 = 0
      · simp only [hEv, show (a + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
        have hEqV : (⟨(a + 1) / 2, by omega⟩ : Fin (d + 2)) = v := Fin.ext (by
          change (a + 1) / 2 = a / 2
          omega)
        exact hEqV ▸ (hInt v).2
      · simp only [hEv, show (a + 1) % 2 = 0 by omega, ↓reduceDIte]
        have hEqS : (⟨(a + 1) / 2, by omega⟩ : Fin (d + 3)) = v.succ := Fin.ext (by
          change (a + 1) / 2 = a / 2 + 1
          omega)
        exact hEqS ▸ (hInt v).1
    have hAltEq : ∀ k, sortedWeight hP.1 k = alt k :=
      revEmb_eq_of_strictAnti (card_allFinset hP.1) hAltMem hAltAnti
    have hEvPos : evenWeightSet P.lam P.mu = posFinset P := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · rw [evenWeightSet_eq_image hP.1] at hz
        rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
        rw [hAltEq ⟨2 * u.1, by omega⟩]
        dsimp only [alt]
        have hHalf : (⟨(2 * u.1) / 2, by omega⟩ : Fin (d + 3)) = u := Fin.ext (by
          change (2 * u.1) / 2 = u.1
          omega)
        simp only [show (2 * u.1) % 2 = 0 by omega, ↓reduceDIte, hHalf]
        exact posStratum_mem hP u
      · rw [(strata_cards_of_admissible hP).1, card_evenWeightSet hP.1]
    have hMemIff : ∀ x, mergedWeight P x ∈ evenWeightSet P.lam P.mu ↔
        mergedNormSign P x = lineSign P := fun x ↦ by
      rw [hEvPos]
      refine ⟨fun hMem ↦ ?_, fun hEq ↦
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEq⟩)⟩
      rcases Finset.mem_image.mp hMem with ⟨y, hy, hyx⟩
      cases mergedWeight_injective hP.1 hyx
      exact (Finset.mem_filter.mp hy).2
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · unfold canonicalEpsLam
      have hU := hP.2.1.1 i
      have hIff := hMemIff (Sum.inl i)
      simp only [mergedWeight, mergedNormSign] at hIff
      split_ifs with hM
      · exact hIff.mp hM
      · have hNe := mt hIff.mpr hM
        omega
    · unfold canonicalEpsMu
      have hU := hP.2.1.2 j
      have hIff := hMemIff (Sum.inr j)
      simp only [mergedWeight, mergedNormSign] at hIff
      split_ifs with hM
      · have hEq := hIff.mp hM
        omega
      · have hNe := mt hIff.mpr hM
        omega
  · rw [pair_ext P ⟨P.lam, canonicalEpsLam P.lam P.mu (lineSign P),
      P.mu, canonicalEpsMu P.lam P.mu (lineSign P)⟩ rfl hEL rfl hEM]
    exact (canonicalPair_interlaced hP.1.1 hP.1.2.1 hP.1.2.2.1 hP.1.2.2.2 hLine).1
/-- Unique signature realization in a Vogan packet with fixed line sign `e₀ ∈ {1, -1}`. -/
theorem unique_interlaced_in_packet {d : ℕ} {lam : Fin (d + 3) → ℤ} {mu : Fin (d + 2) → ℤ}
    (hLam : StrictAnti lam) (hMu : StrictAnti mu) (hParL : ∀ i, lam i % 2 = ((d + 2 : ℕ) : ℤ) % 2)
    (hParM : ∀ j, mu j % 2 = ((d + 1 : ℕ) : ℤ) % 2) {e₀ : ℤ} (he₀ : e₀ = 1 ∨ e₀ = -1) :
    ∃! s : (Fin (d + 3) → ℤ) × (Fin (d + 2) → ℤ),
      IsGGPInterlaced ⟨lam, s.1, mu, s.2⟩ ∧ lineSign ⟨lam, s.1, mu, s.2⟩ = e₀ := by
  refine ⟨(canonicalEpsLam lam mu e₀, canonicalEpsMu lam mu e₀),
    canonicalPair_interlaced hLam hMu hParL hParM he₀, ?_⟩
  rintro ⟨sL, sM⟩ ⟨hInt, hLS⟩
  have hLaw := (isGGPInterlaced_iff_signLaw hInt.1).mp hInt
  rw [hLS] at hLaw
  exact Prod.ext hLaw.1 hLaw.2
/-- Full Vogan sign space $\{+1, -1\}^{d+3} \times \{+1, -1\}^{d+2}$. -/
def voganSignPacket (d : ℕ) : Finset ((Fin (d + 3) → ℤ) × (Fin (d + 2) → ℤ)) :=
  (Fintype.piFinset fun _ : Fin (d + 3) ↦ ({1, -1} : Finset ℤ)) ×ˢ
    (Fintype.piFinset fun _ : Fin (d + 2) ↦ ({1, -1} : Finset ℤ))
/-- Relevant pure-inner-form Vogan $L$-packet of codimension-one sign pairs with line sign `e₀`. -/
def relevantPacket (d : ℕ) (e₀ : ℤ) : Finset ((Fin (d + 3) → ℤ) × (Fin (d + 2) → ℤ)) :=
  (voganSignPacket d).filter fun s ↦ (∑ i, s.1 i) - (∑ j, s.2 j) = e₀
/-- The full Vogan sign space has cardinality $2^{d+3} \cdot 2^{d+2}$. -/
theorem card_voganSignPacket (d : ℕ) : (voganSignPacket d).card = 2 ^ (d + 3) * 2 ^ (d + 2) := by
  rw [voganSignPacket, Finset.card_product, Fintype.card_piFinset_const,
    Fintype.card_piFinset_const, show ({1, -1} : Finset ℤ).card = 2 by decide]
/-- Vandermonde binomial decomposition across codimension-one unitary signatures. -/
theorem codimOne_binomial_sum (d : ℕ) :
    (∑ p₀ ∈ Finset.range (d + 3), (d + 3).choose (p₀ + 1) * (d + 2).choose p₀) =
      (2 * d + 5).choose (d + 3) := by
  rw [show 2 * d + 5 = (d + 3) + (d + 2) by omega, Nat.choose_symm_add,
    show (d + 3) + (d + 2) = (d + 2) + (d + 3) by omega, Nat.add_choose_eq]
  refine Finset.sum_nbij' (fun p₀ ↦ (p₀, d + 2 - p₀)) Prod.fst (fun p₀ hp₀ ↦ ?_)
    (fun xy hxy ↦ Finset.mem_range.mpr (by
      have h := Finset.mem_antidiagonal.mp hxy
      omega))
    (fun _ _ ↦ rfl) (fun ⟨a, b⟩ hxy ↦ ?_) (fun p₀ hp₀ ↦ ?_)
  · rw [Finset.mem_range] at hp₀
    refine Finset.mem_antidiagonal.mpr ?_
    change p₀ + (d + 2 - p₀) = d + 2
    omega
  · have h := Finset.mem_antidiagonal.mp hxy
    refine Prod.ext rfl ?_
    change d + 2 - a = b
    omega
  · rw [Finset.mem_range] at hp₀
    rw [show d + 2 - p₀ = d + 3 - (p₀ + 1) by omega, Nat.choose_symm (by omega), mul_comm]
/-- Across `relevantPacket d e₀`, the sum of geometric multiplicities equals $1$. -/
theorem voganPacket_mult_sum_eq_one {d : ℕ} {lam : Fin (d + 3) → ℤ} {mu : Fin (d + 2) → ℤ}
    (hLam : StrictAnti lam) (hMu : StrictAnti mu) (hParL : ∀ i, lam i % 2 = ((d + 2 : ℕ) : ℤ) % 2)
    (hParM : ∀ j, mu j % 2 = ((d + 1 : ℕ) : ℤ) % 2) {e₀ : ℤ} (he₀ : e₀ = 1 ∨ e₀ = -1) :
    (∑ s ∈ relevantPacket d e₀, geomMultiplicity ⟨lam, s.1, mu, s.2⟩) = 1 := by
  let s₀ : (Fin (d + 3) → ℤ) × (Fin (d + 2) → ℤ) :=
    (canonicalEpsLam lam mu e₀, canonicalEpsMu lam mu e₀)
  have hCan := canonicalPair_interlaced hLam hMu hParL hParM he₀
  have hs₀Mem : s₀ ∈ relevantPacket d e₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hCan.2⟩
    · refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hCan.1.1.2.1.1 i
    · refine Fintype.mem_piFinset.mpr fun j ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hCan.1.1.2.1.2 j
  rw [Finset.sum_eq_single s₀]
  · exact (geomMultiplicity_eq_one_iff hCan.1.1).mpr hCan.1
  · intro s hs hsNe
    rcases Finset.mem_filter.mp hs with ⟨hsV, hsSum⟩
    rcases Finset.mem_product.mp hsV with ⟨hs1, hs2⟩
    have hSignS : IsSignedTorus ⟨lam, s.1, mu, s.2⟩ :=
      ⟨fun i ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
        Fintype.mem_piFinset.mp hs1 i,
       fun j ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using
        Fintype.mem_piFinset.mp hs2 j⟩
    have hLS : lineSign ⟨lam, s.1, mu, s.2⟩ = e₀ := hsSum
    have hAdmS : IsAdmissiblePair ⟨lam, s.1, mu, s.2⟩ :=
      ⟨⟨hLam, hMu, hParL, hParM⟩, hSignS, (isCodimOne_iff_lineSign hSignS).mpr (hLS.symm ▸ he₀)⟩
    exact (geomMultiplicity_eq_zero_iff hAdmS).mpr fun hIntS ↦
      hsNe ((unique_interlaced_in_packet hLam hMu hParL hParM he₀).unique ⟨hIntS, hLS⟩ hCan)
  · exact fun hNot ↦ absurd hs₀Mem hNot
private theorem all_one_of_neg_card_zero {m : ℕ} {v : Fin m → ℤ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) (h0 : (Finset.univ.filter fun i ↦ v i = -1).card = 0)
    (i : Fin m) : v i = 1 :=
  (hv i).resolve_right fun hm1 ↦ Finset.notMem_empty i
    (Finset.card_eq_zero.mp h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm1⟩)
/-- For compact pairs, `IsGGPInterlaced P` reduces to classical Gelfand--Tsetlin interlacing. -/
theorem compact_interlaced_iff_gt {d : ℕ} {P : DiscreteSeriesPair d} (hComp : IsCompactPair P) :
    IsGGPInterlaced P ↔ IsClassicalGT P := by
  have hEL : ∀ i, P.epsLam i = 1 := all_one_of_neg_card_zero hComp.1.2.1.1 hComp.2.1
  have hEM : ∀ j, P.epsMu j = 1 := all_one_of_neg_card_zero hComp.1.2.1.2 hComp.2.2
  have hLS : lineSign P = 1 := by
    unfold lineSign
    simp only [hEL, hEM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul,
      mul_one]
    omega
  have hCards := strata_cards_of_admissible hComp.1
  have hPosLam : posStratum P = P.lam := funext fun u ↦ by
    rw [posStratum_eq_emb hCards.1 u]
    exact revEmb_eq_of_strictAnti hCards.1 (fun i ↦ Finset.mem_image_of_mem (mergedWeight P)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (Sum.inl i),
        by simp only [mergedNormSign, hEL, hLS]⟩)) hComp.1.1.1 u
  have hNegMu : negStratum P = P.mu := funext fun v ↦ by
    rw [negStratum_eq_emb hCards.2 v]
    exact revEmb_eq_of_strictAnti hCards.2 (fun j ↦ Finset.mem_image_of_mem (mergedWeight P)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (Sum.inr j),
        by simp only [mergedNormSign, hEM, hLS]⟩)) hComp.1.1.2.1 v
  unfold IsGGPInterlaced IsClassicalGT
  rw [hPosLam, hNegMu]
  exact ⟨fun ⟨_, h⟩ j ↦ ⟨(h j).2, (h j).1⟩, fun h ↦ ⟨hComp.1, fun v ↦ ⟨(h v).2, (h v).1⟩⟩⟩
/-- For compact unitary pairs, `geomMultiplicity P = 1` iff `IsClassicalGT P`. -/
theorem compact_mult_eq_one_iff_gt {d : ℕ} {P : DiscreteSeriesPair d} (hComp : IsCompactPair P) :
    geomMultiplicity P = 1 ↔ IsClassicalGT P :=
  (geomMultiplicity_eq_one_iff hComp.1).trans (compact_interlaced_iff_gt hComp)
/-! ### Closed Ground Producers and Sharpness Counterexamples -/
/-- Closed $U(2, 1) \times U(1, 1)$ pair with multiplicity $1$ restored by non-compact signs. -/
def indefiniteRankTwo : DiscreteSeriesPair 0 := ⟨![10, 4, 0], ![1, -1, 1], ![9, 7], ![1, -1]⟩
/-- Closed $U(2, 2) \times U(2, 1)$ pair at rank $3$ with `lineSign = -1` and multiplicity $1$. -/
def indefiniteRankThree : DiscreteSeriesPair 1 :=
  ⟨![13, 11, 7, 1], ![-1, 1, 1, -1], ![8, 4, 2], ![1, 1, -1]⟩
/-- Closed compact $U(3, 0) \times U(2, 0)$ Gelfand--Tsetlin interlaced discrete-series pair. -/
def compactGoodTwo : DiscreteSeriesPair 0 := ⟨![10, 6, 0], ![1, 1, 1], ![9, 3], ![1, 1]⟩
/-- Closed compact $U(4, 0) \times U(3, 0)$ Gelfand--Tsetlin interlaced discrete-series pair. -/
def compactGoodThree : DiscreteSeriesPair 1 :=
  ⟨![13, 9, 5, 1], ![1, 1, 1, 1], ![12, 8, 4], ![1, 1, 1]⟩
/-- Sharpness pair (i): classical GT weights with misplaced signs on $U(2, 1) \times U(1, 1)$. -/
def wrongSignPair : DiscreteSeriesPair 0 := ⟨![10, 6, 0], ![1, -1, 1], ![9, 3], ![1, -1]⟩
/-- Sharpness pair (ii): compact $U(3, 0) \times U(2, 0)$ pair violating classical interlacing. -/
def compactGapPair : DiscreteSeriesPair 0 := ⟨![10, 4, 0], ![1, 1, 1], ![9, 7], ![1, 1]⟩
/-- Sharpness pair (iii): $U(3, 0) \times U(1, 1)$ violating $|p_1 - p_0| + |q_1 - q_0| = 1$. -/
def sigMismatchPair : DiscreteSeriesPair 0 := ⟨![10, 6, 0], ![1, 1, 1], ![9, 3], ![1, -1]⟩
/-- Degenerate non-monotone, non-unit-signed tuple serving as a negative ground witness. -/
def degeneratePair : DiscreteSeriesPair 0 := ⟨![4, 10, 0], ![2, -1, 1], ![9, 7], ![1, -1]⟩
/-- Closed regular eigenangle vector $(\pi/2, \pi)$ on the rank-$2$ compact torus $U(1)^2$. -/
noncomputable def regularTorusTwo : Fin 2 → ℝ := ![Real.pi / 2, Real.pi]
/-- Closed swapped regular eigenangle vector $(\pi, \pi/2)$ on $U(1)^2$. -/
noncomputable def regularTorusSwap : Fin 2 → ℝ := ![Real.pi, Real.pi / 2]
/-- Closed singular eigenangle vector $(0, \pi)$ on $U(1)^2$ with first eigenvalue $1$. -/
noncomputable def singularTorusTwo : Fin 2 → ℝ := ![0, Real.pi]
private theorem strata_eq_of_mem {d : ℕ} {P : DiscreteSeriesPair d} (hP : IsAdmissiblePair P)
    {a : Fin (d + 3) → ℤ} {b : Fin (d + 2) → ℤ} (hMa : ∀ u, a u ∈ posFinset P)
    (hAa : ∀ x y, x < y → a y < a x) (hMb : ∀ v, b v ∈ negFinset P)
    (hAb : ∀ x y, x < y → b y < b x) : posStratum P = a ∧ negStratum P = b :=
  have hC := strata_cards_of_admissible hP
  ⟨funext fun u ↦ (posStratum_eq_emb hC.1 u).trans
      (revEmb_eq_of_strictAnti hC.1 hMa (fun _ _ h ↦ hAa _ _ h) u),
   funext fun v ↦ (negStratum_eq_emb hC.2 v).trans
      (revEmb_eq_of_strictAnti hC.2 hMb (fun _ _ h ↦ hAb _ _ h) v)⟩
/-- Explicit coordinate projections of `indefiniteRankTwo`. -/
theorem indefiniteRankTwo_coords : indefiniteRankTwo.lam 0 = 10 ∧ indefiniteRankTwo.epsLam 1 = -1 ∧
      indefiniteRankTwo.mu 0 = 9 ∧ indefiniteRankTwo.epsMu 1 = -1 := by decide
/-- Positive ground verification of `indefiniteRankTwo` across admissibility predicates. -/
theorem indefiniteRankTwo_valid : IsRegularWeights indefiniteRankTwo ∧
    IsSignedTorus indefiniteRankTwo ∧ IsCodimOne indefiniteRankTwo ∧
      IsAdmissiblePair indefiniteRankTwo := by decide
/-- Positive ground verification of `indefiniteRankThree` across admissibility predicates. -/
theorem indefiniteRankThree_valid : IsRegularWeights indefiniteRankThree ∧
    IsSignedTorus indefiniteRankThree ∧ IsCodimOne indefiniteRankThree ∧
      IsAdmissiblePair indefiniteRankThree := by decide
/-- Positive ground verification of `compactGoodTwo` on $U(3, 0) \times U(2, 0)$. -/
theorem compactGoodTwo_valid : IsCompactPair compactGoodTwo ∧ IsClassicalGT compactGoodTwo ∧
      IsGGPInterlaced compactGoodTwo ∧ (geomMultiplicity compactGoodTwo = 1) :=
  ⟨by decide, by decide, (compact_interlaced_iff_gt (by decide)).mpr (by decide),
    (compact_mult_eq_one_iff_gt (by decide)).mpr (by decide)⟩
/-- Positive ground verification of `compactGoodThree` on $U(4, 0) \times U(3, 0)$. -/
theorem compactGoodThree_valid : IsCompactPair compactGoodThree ∧ IsClassicalGT compactGoodThree ∧
      IsGGPInterlaced compactGoodThree ∧ (geomMultiplicity compactGoodThree = 1) :=
  ⟨by decide, by decide, (compact_interlaced_iff_gt (by decide)).mpr (by decide),
    (compact_mult_eq_one_iff_gt (by decide)).mpr (by decide)⟩
/-- Ground interlacing verification for `indefiniteRankTwo` and `indefiniteRankThree`. -/
theorem indefinite_interlaced_pair :
    IsGGPInterlaced indefiniteRankTwo ∧ IsGGPInterlaced indefiniteRankThree ∧
      ¬ IsCompactPair indefiniteRankTwo := by
  have h2 := strata_eq_of_mem indefiniteRankTwo_valid.2.2.2 (a := ![10, 7, 0]) (b := ![9, 4])
    (by decide) (by decide) (by decide) (by decide)
  have h3 := strata_eq_of_mem indefiniteRankThree_valid.2.2.2 (a := ![13, 8, 4, 1])
    (b := ![11, 7, 2]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨indefiniteRankTwo_valid.2.2.2, ?_⟩, ⟨indefiniteRankThree_valid.2.2.2, ?_⟩, by decide⟩
  · rw [h2.1, h2.2]
    decide
  · rw [h3.1, h3.2]
    decide
/-- Negative ground witnesses for regularity, unit signs, and codimension-one signatures. -/
theorem degenerate_negative_pair :
    ¬ IsRegularWeights degeneratePair ∧ ¬ IsSignedTorus degeneratePair ∧
      ¬ IsCodimOne sigMismatchPair ∧ ¬ IsAdmissiblePair sigMismatchPair := by decide
/-- Negative ground witnesses for classical Gelfand--Tsetlin and GGP interlacing. -/
theorem noninterlaced_negative_pair :
    ¬ IsClassicalGT compactGapPair ∧ ¬ IsGGPInterlaced wrongSignPair := by
  have hw := strata_eq_of_mem (by decide : IsAdmissiblePair wrongSignPair) (a := ![10, 3, 0])
    (b := ![9, 6]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by decide, fun ⟨_, hInt⟩ ↦ ?_⟩
  rw [hw.1, hw.2] at hInt
  exact absurd hInt (by decide)
private theorem exp_pi_half_I : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [Complex.ofReal_div, Complex.ofReal_ofNat,
    show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]
private theorem exp_pi_I : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 :=
  mul_comm Complex.I (Real.pi : ℂ) ▸ Complex.exp_pi_mul_I
private theorem ne_of_re_ne {z w : ℂ} (h : z.re ≠ w.re) : z ≠ w := fun e ↦ h (congrArg Complex.re e)
/-- `regularTorusTwo` is a regular torus configuration on $U(1)^2$. -/
theorem regularTorusTwo_regular : IsRegularTorus 0 regularTorusTwo := by
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [weylDenom_eq_vandermonde, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.prod_singleton, Finset.prod_empty, mul_one]
    simp only [regularTorusTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exp_pi_half_I, exp_pi_I]
    exact ne_of_re_ne (by norm_num)
  · fin_cases j
    · simp only [regularTorusTwo, Fin.zero_eta, Matrix.cons_val_zero, exp_pi_half_I]
      exact ne_of_re_ne (by norm_num)
    · simp only [regularTorusTwo, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        exp_pi_I]
      exact ne_of_re_ne (by norm_num)
/-- `regularTorusSwap` is a regular torus configuration on $U(1)^2$. -/
theorem regularTorusSwap_regular : IsRegularTorus 0 regularTorusSwap := by
  have hComp : regularTorusSwap = regularTorusTwo ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j
    · rfl
    · rfl
  refine ⟨?_, fun j ↦ hComp ▸ regularTorusTwo_regular.2 (Equiv.swap 0 1 j)⟩
  rw [weylDenom, hComp, weylNumerator_perm_angles, ← weylDenom]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) regularTorusTwo_regular.1
/-- `singularTorusTwo` fails `IsRegularTorus` at the trivial eigenvalue $e^{i \cdot 0} = 1$. -/
theorem singularTorusTwo_not_regular : ¬ IsRegularTorus 0 singularTorusTwo := fun ⟨_, hNoOne⟩ ↦
  hNoOne 0 (by simp only [singularTorusTwo, Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero])
/-- Merged weight/sign, interlacing matrix trace, and even stratum size on `indefiniteRankTwo`. -/
theorem indefiniteRankTwo_strata_eval :
    mergedWeight indefiniteRankTwo (Sum.inl 0) + mergedNormSign indefiniteRankTwo (Sum.inr 1) =
        11 ∧
      (interlacingMat indefiniteRankTwo).trace = 2 ∧
      (evenWeightSet indefiniteRankTwo.lam indefiniteRankTwo.mu).card = 3 := by
  have h2 := strata_eq_of_mem indefiniteRankTwo_valid.2.2.2 (a := ![10, 7, 0]) (b := ![9, 4])
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨by decide, ?_, card_evenWeightSet indefiniteRankTwo_valid.1⟩
  unfold Matrix.trace Matrix.diag interlacingMat
  rw [h2.1, h2.2]
  decide
/-- Orthogonal-line sign of `degeneratePair` and trivial eigenvalue of `singularTorusTwo`. -/
theorem degenerate_singular_eval :
    lineSign degeneratePair = 2 ∧
      Complex.exp (Complex.I * (singularTorusTwo 0 : ℂ)) = 1 :=
  ⟨by decide, by
    simp only [singularTorusTwo, Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]⟩
/-- Sharpness theorem (i): classical GT weights with misplaced signs yield multiplicity $0$. -/
theorem sharpness_wrong_sign : IsAdmissiblePair wrongSignPair ∧ IsClassicalGT wrongSignPair ∧
      (geomMultiplicity wrongSignPair = 0) :=
  ⟨by decide, by decide,
    (geomMultiplicity_eq_zero_iff (by decide)).mpr noninterlaced_negative_pair.2⟩
/-- Sharpness theorem (ii): non-compact sign flips restore multiplicity $1$ from compact $0$. -/
theorem sharpness_noncompact_restore :
    IsCompactPair compactGapPair ∧ (geomMultiplicity compactGapPair = 0) ∧
      (geomMultiplicity indefiniteRankTwo = 1) ∧ (indefiniteRankTwo.lam = compactGapPair.lam) :=
  ⟨by decide, (geomMultiplicity_eq_zero_iff (by decide)).mpr
    (mt (compact_interlaced_iff_gt (by decide)).mp noninterlaced_negative_pair.1),
    (geomMultiplicity_eq_one_iff indefiniteRankTwo_valid.2.2.2).mpr indefinite_interlaced_pair.1,
    rfl⟩
/-- Sharpness theorem (iii): signature mismatch on $U(3, 0) \times U(1, 1)$ yields zero. -/
theorem sharpness_sig_mismatch : IsRegularWeights sigMismatchPair ∧ IsSignedTorus sigMismatchPair ∧
      (posCountLam sigMismatchPair + negCountLam sigMismatchPair = 3) ∧
      (geomMultiplicity sigMismatchPair = 0) :=
  ⟨by decide, by decide, by decide, geomMult_of_not_codimOne (by decide)
    degenerate_negative_pair.2.2.1⟩
end RepresentationTheory.RealReductive.ArchimedeanInterlacingSum
end
