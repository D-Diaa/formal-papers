module

public import PaperLib.Analysis.MeromorphicDifference.Shift
public import PaperLib.Analysis.MeromorphicDifference.MatrixSystem

/-!
# Local Valuation-Ring Factorization for Meromorphic Matrices

This module develops entire lifts to `MeromorphicFunction ℂ`, local regularity predicates
`IsRegularAt` and `IsGLRegularAt` at points of `ℂ`, local Smith-style diagonalization over the
valuation ring $\mathcal{O}_w = \{f \in \mathcal{M}(\mathbb{C}) \mid \mathrm{ord}_w(f) \ge 0\}$,
and uniform-length alternating unitriangular factorization of locally regular invertible matrices
over $\mathcal{O}_w$.

## Main declarations

- `TauCeti.RiemannSurface.MeromorphicFunction.ofEntire`,
  `TauCeti.RiemannSurface.MeromorphicFunction.ofEntireMatrix`: lifts of entire scalar and matrix
  functions to `MeromorphicFunction ℂ`.
- `TauCeti.RiemannSurface.MeromorphicFunction.IsRegularAt`,
  `TauCeti.RiemannSurface.MeromorphicFunction.IsGLRegularAt`: local holomorphy and local
  $\mathrm{GL}_m(\mathcal{O}_w)$ regularity predicates at $w \in \mathbb{C}$.
- `TauCeti.RiemannSurface.MeromorphicFunction.exists_diag_factor_at`: local diagonalization
  $M = L \cdot \mathrm{diag}((z - w)^{k_i}) \cdot R$ with $L, R \in \mathrm{GL}_m(\mathcal{O}_w)$.
- `TauCeti.RiemannSurface.MeromorphicFunction.exists_unitriangular_factor_at`: factorization
  $R = D \cdot \prod_{r=0}^{2m} E_r$ into a regular diagonal unit and $2m + 1$ alternating
  upper/lower unitriangular matrices over $\mathcal{O}_w$.
-/

public noncomputable section

open Filter Function OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Entire lifts and valuation helpers -/

section EntireLift

/-- Lift an entire function $f : \mathbb{C} \to \mathbb{C}$ to `MeromorphicFunction ℂ`. -/
def ofEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f) : MeromorphicFunction ℂ :=
  ofMeromorphic fun z ↦ by
    rw [TauCeti.RiemannSurface.meromorphicAt_def]
    simpa [chartAt_self_eq] using (hf.analyticAt z).meromorphicAt

/-- Evaluation of `ofEntire hf` at every $z \in \mathbb{C}$. -/
@[simp]
theorem ofEntire_apply {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    ofEntire hf z = (f z : OnePoint ℂ) := by
  rw [ofEntire]
  exact ofMeromorphic_apply_of_continuousAt _ hf.continuous.continuousAt

/-- Finite part of `ofEntire hf` equals $f$. -/
@[simp]
theorem finitePart_ofEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    (ofEntire hf).finitePart z = f z :=
  finitePart_of_eq_coe (ofEntire_apply hf z)

/-- The order of `ofEntire hf` at $z$ equals `_root_.meromorphicOrderAt f z`. -/
theorem order_ofEntire_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    order z (ofEntire hf) = _root_.meromorphicOrderAt f z := by
  rw [order_apply, show (ofEntire hf).finitePart = f from funext (finitePart_ofEntire hf),
    TauCeti.RiemannSurface.meromorphicOrderAt_def]
  simp [chartAt_self_eq]

/-- Every entire lift has nonnegative order everywhere on $\mathbb{C}$. -/
theorem order_ofEntire_nonneg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    0 ≤ order z (ofEntire hf) := by
  rw [order_ofEntire_eq]
  exact (hf.analyticAt z).meromorphicOrderAt_nonneg

/-- Lift an entrywise-entire matrix function $F : \mathbb{C} \to M_\iota(\mathbb{C})$ to
`Matrix ι ι (MeromorphicFunction ℂ)`. -/
@[expose] def ofEntireMatrix {ι : Type*} {F : ℂ → Matrix ι ι ℂ}
    (hF : ∀ i j, Differentiable ℂ (fun z ↦ F z i j)) :
    Matrix ι ι (MeromorphicFunction ℂ) :=
  Matrix.of fun i j ↦ ofEntire (hF i j)

/-- Entrywise evaluation of `ofEntireMatrix hF` at $z \in \mathbb{C}$. -/
@[simp]
theorem ofEntireMatrix_apply {ι : Type*} {F : ℂ → Matrix ι ι ℂ}
    (hF : ∀ i j, Differentiable ℂ (fun z ↦ F z i j)) (i j : ι) (z : ℂ) :
    ofEntireMatrix hF i j z = (F z i j : OnePoint ℂ) := by
  simp [ofEntireMatrix]

/-- Entrywise finite part of `ofEntireMatrix hF` at $z \in \mathbb{C}$. -/
@[simp]
theorem finitePart_ofEntireMatrix {ι : Type*} {F : ℂ → Matrix ι ι ℂ}
    (hF : ∀ i j, Differentiable ℂ (fun z ↦ F z i j)) (i j : ι) (z : ℂ) :
    (ofEntireMatrix hF i j).finitePart z = F z i j :=
  finitePart_of_eq_coe (ofEntireMatrix_apply hF i j z)

/-- Shift of `ofEntireMatrix hF` equals `ofEntireMatrix` of the translated function. -/
theorem mapMatrix_shiftAlgEquiv_ofEntireMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℂ → Matrix ι ι ℂ} (hF : ∀ i j, Differentiable ℂ (fun z ↦ F z i j)) (c : ℂ) :
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix
        (ofEntireMatrix hF) =
      ofEntireMatrix (F := fun z ↦ F (z + c))
        (fun i j ↦ (hF i j).comp (differentiable_id.add_const c)) := by
  ext i j z
  simp [Matrix.map_apply, shiftAlgEquiv_apply_apply]

/-- Multiplication of `ofEntireMatrix` lifts equals the lift of pointwise matrix multiplication. -/
theorem ofEntireMatrix_mul {ι : Type*} [Fintype ι]
    {F G : ℂ → Matrix ι ι ℂ}
    (hF : ∀ i j, Differentiable ℂ (fun z ↦ F z i j))
    (hG : ∀ i j, Differentiable ℂ (fun z ↦ G z i j)) :
    ofEntireMatrix hF * ofEntireMatrix hG =
      ofEntireMatrix (F := fun z ↦ F z * G z) (fun i j ↦ by
        simpa [Matrix.mul_apply] using
          Differentiable.fun_sum fun k _ ↦ (hF i k).mul (hG k j)) := by
  ext i j z
  rw [Matrix.mul_apply, ofEntireMatrix_apply, Matrix.mul_apply]
  exact sum_apply_of_eq_coe fun k _ ↦
    mul_apply_of_eq_coe (ofEntireMatrix_apply hF i k z) (ofEntireMatrix_apply hG k j z)

/-- A meromorphic function with nonnegative order everywhere on $\mathbb{C}$ has entire
`finitePart`. -/
theorem differentiable_finitePart_of_forall_order_nonneg {f : MeromorphicFunction ℂ}
    (hf : ∀ z : ℂ, 0 ≤ order z f) : Differentiable ℂ f.finitePart := fun z ↦
  (f.mdifferentiableAt_finitePart (order_nonneg_iff.mp (hf z))).differentiableAt

/-- Reconstruction of a pole-free meromorphic function from its entire `finitePart`. -/
theorem ofEntire_finitePart {f : MeromorphicFunction ℂ} (hf : ∀ z : ℂ, 0 ≤ order z f) :
    ofEntire (differentiable_finitePart_of_forall_order_nonneg hf) = f := by
  ext z
  rw [ofEntire_apply, coe_finitePart (order_nonneg_iff.mp (hf z))]

end EntireLift

/-! ### Local matrix regularity and valuation-ring algebra -/

section LocalRegular

/-- A meromorphic matrix is regular at $w \in \mathbb{C}$ if every entry has nonnegative order
at $w$. -/
@[expose] def IsRegularAt {m : ℕ} (w : ℂ) (M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) :
    Prop :=
  ∀ i j, 0 ≤ order w (M i j)

/-- A meromorphic matrix is GL-regular at $w \in \mathbb{C}$ if it is invertible over
$\mathcal{M}(\mathbb{C})$ and both it and its inverse are regular at $w$. -/
@[expose] def IsGLRegularAt {m : ℕ} (w : ℂ) (M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) :
    Prop :=
  ∃ U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ),
    U.1 = M ∧ IsRegularAt w U.1 ∧ IsRegularAt w (U⁻¹).1

/-- A matrix is upper unitriangular if its diagonal is $1$ and all entries below the diagonal
vanish. -/
@[expose] def IsUpperUnitriangular {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) : Prop :=
  (∀ i, M i i = 1) ∧ (∀ i j, j < i → M i j = 0)

/-- A matrix is lower unitriangular if its diagonal is $1$ and all entries above the diagonal
vanish. -/
@[expose] def IsLowerUnitriangular {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) : Prop :=
  (∀ i, M i i = 1) ∧ (∀ i j, i < j → M i j = 0)

theorem order_prod {ι : Type*} (s : Finset ι) (w : ℂ) (f : ι → MeromorphicFunction ℂ) :
    order w (∏ i ∈ s, f i) = ∑ i ∈ s, order w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(order w).map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (order w).map_mul, ih]

theorem order_pow (w : ℂ) (f : MeromorphicFunction ℂ) (n : ℕ) :
    order w (f ^ n) = n • order w f := by
  induction n with
  | zero => simp [(order w).map_one]
  | succ n ih =>
    rw [pow_succ, (order w).map_mul, ih, succ_nsmul]

theorem order_zpow (w : ℂ) {f : MeromorphicFunction ℂ} {k : ℤ} {a : ℤ}
    (hf : order w f = (a : WithTop ℤ)) :
    order w (f ^ k) = ((k * a : ℤ) : WithTop ℤ) := by
  cases k with
  | ofNat n =>
    change order w (f ^ (n : ℤ)) = (((n : ℤ) * a : ℤ) : WithTop ℤ)
    rw [zpow_natCast, order_pow, hf, ← WithTop.coe_nsmul, nsmul_eq_mul]
  | negSucc n =>
    rw [zpow_negSucc, AddValuation.map_inv, order_pow, hf, ← WithTop.coe_nsmul, nsmul_eq_mul]
    change ((-((n + 1 : ℕ) * a : ℤ) : ℤ) : WithTop ℤ) = _
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem order_nonneg_add {w : ℂ} {f g : MeromorphicFunction ℂ}
    (hf : 0 ≤ order w f) (hg : 0 ≤ order w g) : 0 ≤ order w (f + g) :=
  (le_min hf hg).trans ((order w).map_add f g)

theorem order_nonneg_sub {w : ℂ} {f g : MeromorphicFunction ℂ}
    (hf : 0 ≤ order w f) (hg : 0 ≤ order w g) : 0 ≤ order w (f - g) :=
  AddValuation.map_le_sub (order w) hf hg

theorem order_nonneg_mul {w : ℂ} {f g : MeromorphicFunction ℂ}
    (hf : 0 ≤ order w f) (hg : 0 ≤ order w g) : 0 ≤ order w (f * g) := by
  rw [(order w).map_mul]
  exact add_nonneg hf hg

theorem order_nonneg_sum {ι : Type*} (s : Finset ι) {w : ℂ}
    {f : ι → MeromorphicFunction ℂ} (hf : ∀ i ∈ s, 0 ≤ order w (f i)) :
    0 ≤ order w (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum (order w) hf

theorem order_nonneg_prod {ι : Type*} (s : Finset ι) {w : ℂ}
    {f : ι → MeromorphicFunction ℂ} (hf : ∀ i ∈ s, 0 ≤ order w (f i)) :
    0 ≤ order w (∏ i ∈ s, f i) := by
  rw [order_prod]
  exact Finset.sum_nonneg hf

theorem isRegularAt_one {m : ℕ} (w : ℂ) :
    IsRegularAt w (1 : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) := by
  intro i j
  by_cases h : i = j
  · subst h; simp [(order w).map_one]
  · simp [Matrix.one_apply_ne h, (order w).map_zero]

theorem isRegularAt_add {m : ℕ} {w : ℂ}
    {A B : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hA : IsRegularAt w A) (hB : IsRegularAt w B) : IsRegularAt w (A + B) :=
  fun i j ↦ order_nonneg_add (hA i j) (hB i j)

theorem isRegularAt_mul {m : ℕ} {w : ℂ}
    {A B : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hA : IsRegularAt w A) (hB : IsRegularAt w B) : IsRegularAt w (A * B) :=
  fun i j ↦ by
    rw [Matrix.mul_apply]
    exact order_nonneg_sum _ fun k _ ↦ order_nonneg_mul (hA i k) (hB k j)

theorem isRegularAt_det {m : ℕ} {w : ℂ}
    {A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)} (hA : IsRegularAt w A) :
    0 ≤ order w A.det := by
  rw [Matrix.det_apply]
  refine order_nonneg_sum _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : 0 ≤ order w ((Equiv.Perm.sign σ : ℤ) : MeromorphicFunction ℂ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact order_nonneg_mul hsign (order_nonneg_prod _ fun i _ ↦ hA (σ i) i)

theorem isRegularAt_adjugate {m : ℕ} {w : ℂ}
    {A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)} (hA : IsRegularAt w A) :
    IsRegularAt w A.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine isRegularAt_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hci : c = i
    · subst hci; simp
    · simp [Pi.single_eq_of_ne hci]
  · rw [Matrix.updateRow_ne hr]
    exact hA r c

theorem isGLRegularAt_one {m : ℕ} (w : ℂ) :
    IsGLRegularAt w (1 : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) :=
  ⟨1, rfl, isRegularAt_one w, isRegularAt_one w⟩

theorem isGLRegularAt_mul {m : ℕ} {w : ℂ}
    {A B : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hA : IsGLRegularAt w A) (hB : IsGLRegularAt w B) : IsGLRegularAt w (A * B) := by
  rcases hA with ⟨U, rfl, hU, hUi⟩
  rcases hB with ⟨V, rfl, hV, hVi⟩
  refine ⟨U * V, rfl, isRegularAt_mul hU hV, ?_⟩
  rw [mul_inv_rev]
  exact isRegularAt_mul hVi hUi

theorem isGLRegularAt_inv {m : ℕ} {w : ℂ}
    {U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)}
    (hU : IsGLRegularAt w U.1) : IsGLRegularAt w (U⁻¹).1 := by
  rcases hU with ⟨V, hVU, hV, hVi⟩
  have hUV : V = U := Units.ext hVU
  subst hUV
  exact ⟨V⁻¹, rfl, hVi, by simpa using hV⟩

theorem order_det_eq_zero_of_isGLRegularAt {m : ℕ} {w : ℂ}
    {A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)} (hA : IsGLRegularAt w A) :
    order w A.det = 0 := by
  rcases hA with ⟨U, rfl, hU, hUi⟩
  have h1 : 0 ≤ order w U.1.det := isRegularAt_det hU
  have h2 : 0 ≤ order w (U⁻¹).1.det := isRegularAt_det hUi
  have hprod : order w U.1.det + order w (U⁻¹).1.det = 0 := by
    rw [← (order w).map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, (order w).map_one]
  cases ha : order w U.1.det with
  | top =>
    rw [ha] at hprod
    exact absurd hprod (by simp)
  | coe x =>
    cases hb : order w (U⁻¹).1.det with
    | top =>
      rw [hb] at hprod
      exact absurd hprod (by simp)
    | coe y =>
      rw [ha] at h1 hprod
      rw [hb] at h2 hprod
      have hx : (0 : ℤ) ≤ x := WithTop.coe_le_coe.mp h1
      have hy : (0 : ℤ) ≤ y := WithTop.coe_le_coe.mp h2
      have hxy : x + y = 0 := WithTop.coe_eq_coe.mp hprod
      have hx0 : x = 0 := by omega
      rw [hx0]; rfl

theorem isGLRegularAt_of_isRegularAt_of_order_det_eq_zero {m : ℕ} {w : ℂ}
    {A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hA : IsRegularAt w A) (hdet : order w A.det = 0) : IsGLRegularAt w A := by
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, (order w).map_zero] at hdet
    exact WithTop.top_ne_zero hdet
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hAu.unit, rfl, hA, ?_⟩
  have hinv_eq : (hAu.unit⁻¹).1 = A.det⁻¹ • A.adjugate := by
    have hmul : A * (A.det⁻¹ • A.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    calc (hAu.unit⁻¹).1 = (hAu.unit⁻¹).1 * (A * (A.det⁻¹ • A.adjugate)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((hAu.unit⁻¹ * hAu.unit).1) * (A.det⁻¹ • A.adjugate) := by
          rw [Units.val_mul, Matrix.mul_assoc]; rfl
      _ = A.det⁻¹ • A.adjugate := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [hinv_eq]
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  have hdet_inv : 0 ≤ order w A.det⁻¹ := by
    rw [AddValuation.map_inv, hdet, neg_zero]
  exact order_nonneg_mul hdet_inv (isRegularAt_adjugate hA i j)

theorem isRegularAt_shiftAlgEquiv {m : ℕ} (c w : ℂ)
    (A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) :
    IsRegularAt w ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix A)
      ↔ IsRegularAt (w + c) A := by
  simp only [IsRegularAt, RingHom.mapMatrix_apply, Matrix.map_apply]
  refine forall₂_congr fun i j ↦ ?_
  change 0 ≤ order w (shiftAlgEquiv c (A i j)) ↔ 0 ≤ order (w + c) (A i j)
  rw [order_shiftAlgEquiv]

theorem isGLRegularAt_shiftAlgEquiv {m : ℕ} (c w : ℂ)
    (A : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) :
    IsGLRegularAt w
        ((shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix A) ↔
      IsGLRegularAt (w + c) A := by
  let φ : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) →+*
      Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
    (shiftAlgEquiv c : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix
  let ψ : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) →+*
      Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
    (shiftAlgEquiv (-c) : MeromorphicFunction ℂ →+* MeromorphicFunction ℂ).mapMatrix
  have hψφ : ∀ M, ψ (φ M) = M := fun M ↦ by
    apply Matrix.ext
    intro i j
    change shiftAlgEquiv (-c) (shiftAlgEquiv c (M i j)) = M i j
    rw [shiftAlgEquiv_add_apply, neg_add_cancel, shiftAlgEquiv_zero]
    rfl
  constructor
  · rintro ⟨U, hUeq, hU, hUi⟩
    let V : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
      ⟨ψ U.1, ψ (U⁻¹).1,
        by rw [← map_mul, Units.mul_inv, map_one],
        by rw [← map_mul, Units.inv_mul, map_one]⟩
    refine ⟨V, ?_, ?_, ?_⟩
    · change ψ U.1 = A; rw [hUeq, hψφ]
    · exact (isRegularAt_shiftAlgEquiv (-c) (w + c) U.1).mpr
        (by simpa [add_neg_cancel_right] using hU)
    · exact (isRegularAt_shiftAlgEquiv (-c) (w + c) (U⁻¹).1).mpr
        (by simpa [add_neg_cancel_right] using hUi)
  · rintro ⟨U, hUeq, hU, hUi⟩
    let V : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ) :=
      ⟨φ U.1, φ (U⁻¹).1,
        by rw [← map_mul, Units.mul_inv, map_one],
        by rw [← map_mul, Units.inv_mul, map_one]⟩
    refine ⟨V, ?_, ?_, ?_⟩
    · change φ U.1 = φ A; rw [hUeq]
    · exact (isRegularAt_shiftAlgEquiv c w U.1).mpr hU
    · exact (isRegularAt_shiftAlgEquiv c w (U⁻¹).1).mpr hUi

theorem isGLRegularAt_diagonal {m : ℕ} {w : ℂ} {d : Fin m → MeromorphicFunction ℂ}
    (hd : ∀ i, order w (d i) = 0) : IsGLRegularAt w (Matrix.diagonal d) := by
  refine isGLRegularAt_of_isRegularAt_of_order_det_eq_zero ?_ ?_
  · intro i j
    by_cases h : i = j
    · subst h; simp [hd i]
    · simp [Matrix.diagonal_apply_ne _ h]
  · rw [Matrix.det_diagonal, order_prod]
    exact Finset.sum_eq_zero fun i _ ↦ hd i

theorem isGLRegularAt_of_upperUnitriangular {m : ℕ} {w : ℂ}
    {U : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hreg : IsRegularAt w U) (hU : IsUpperUnitriangular U) :
    IsGLRegularAt w U := by
  refine isGLRegularAt_of_isRegularAt_of_order_det_eq_zero hreg ?_
  rw [Matrix.det_of_isUpperTriangular (fun i j h ↦ hU.2 i j h),
    Finset.prod_eq_one (fun i _ ↦ hU.1 i), (order w).map_one]

theorem isGLRegularAt_of_lowerUnitriangular {m : ℕ} {w : ℂ}
    {L : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hreg : IsRegularAt w L) (hL : IsLowerUnitriangular L) :
    IsGLRegularAt w L := by
  refine isGLRegularAt_of_isRegularAt_of_order_det_eq_zero hreg ?_
  rw [Matrix.det_of_isLowerTriangular L (fun i j h ↦ hL.2 i j h),
    Finset.prod_eq_one (fun i _ ↦ hL.1 i), (order w).map_one]

private lemma order_unit_of_add_gt {w : ℂ} {a b : MeromorphicFunction ℂ}
    (ha : 0 < order w a) (hb : order w b = 0) : order w (a + b) = 0 := by
  have hlt : order w b < order w a := by rwa [hb]
  rw [add_comm, AddValuation.map_add_eq_of_lt_left (order w) hlt, hb]

end LocalRegular

/-! ### Local diagonalization and unitriangular factorization over $\mathcal{O}_w$ -/

section LocalFactorization

private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) (MeromorphicFunction ℂ) :=
  Matrix.of fun i j ↦ if σ i = j then 1 else 0

private lemma permMat_mul_self_of_invol {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, σ (σ i) = i) : permMat σ * permMat σ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [permMat, hσ i, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [permMat, hk.symm]
  · intro h; exact absurd (Finset.mem_univ (σ i)) h

private lemma permMat_mul_mul_permMat {n : ℕ} {σL σR : Equiv.Perm (Fin n)}
    (hR : ∀ j, σR (σR j) = j) (M : Matrix (Fin n) (Fin n) (MeromorphicFunction ℂ)) (i j : Fin n) :
    (permMat σL * M * permMat σR) i j = M (σL i) (σR j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σR j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σL i)]
    · simp [permMat, hR j]
    · intro k _ hk; simp [permMat, hk.symm]
    · intro h; exact absurd (Finset.mem_univ (σL i)) h
  · intro k _ hk
    have hne : σR k ≠ j := fun h ↦ hk (by rw [← hR k, h])
    simp [permMat, hne]
  · intro h; exact absurd (Finset.mem_univ (σR j)) h

private lemma isRegularAt_permMat {n : ℕ} (w : ℂ) (σ : Equiv.Perm (Fin n)) :
    IsRegularAt w (permMat σ) := fun i j ↦ by
  dsimp [permMat]; split_ifs <;> simp

private lemma order_neg_div_nonneg {w : ℂ} {a b : MeromorphicFunction ℂ}
    (ha : a ≠ 0) (hle : order w a ≤ order w b) : 0 ≤ order w (-(b / a)) := by
  rw [AddValuation.map_neg, AddValuation.map_div]
  have hne0 : order w a ≠ ⊤ := (order w).ne_top_iff.mpr ha
  cases h0 : order w a with
  | top => exact absurd h0 hne0
  | coe x =>
    cases hb : order w b with
    | top => simp
    | coe y =>
      rw [h0, hb] at hle
      have hxy : x ≤ y := WithTop.coe_le_coe.mp hle
      change (0 : WithTop ℤ) ≤ ((y - x : ℤ) : WithTop ℤ)
      exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hxy)

/-- Local Smith-style diagonalization of an invertible meromorphic matrix at $w \in \mathbb{C}$:
$M = L \cdot \mathrm{diag}((z - w)^{k_i}) \cdot R$ with $L, R$ GL-regular at $w$. -/
theorem exists_diag_factor_at :
    ∀ {m : ℕ} (w : ℂ) (M : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)),
      ∃ (L R : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)) (k : Fin m → ℤ),
        IsGLRegularAt w L.1 ∧ IsGLRegularAt w R.1 ∧
          M.1 = L.1 * Matrix.diagonal (fun i ↦
            (planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w) ^ (k i)) * R.1
  | 0, _, _ => by
    refine ⟨1, 1, Fin.elim0, isGLRegularAt_one _, isGLRegularAt_one _, ?_⟩
    ext i; exact Fin.elim0 i
  | m + 1, w, M => by
    classical
    have hne_all : ∃ p : Fin (m + 1) × Fin (m + 1), M.1 p.1 p.2 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hM0 : M.1 = 0 := Matrix.ext fun i j ↦ h0 (i, j)
      have h10 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ)) = 0 := by
        simpa [hM0] using (Units.mul_inv M).symm
      have h00 := congrArg
        (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ) ↦ X 0 0) h10
      simp at h00
    let S : Finset (Fin (m + 1) × Fin (m + 1)) :=
      Finset.univ.filter (fun p ↦ M.1 p.1 p.2 ≠ 0)
    have hSne : S.Nonempty := by
      rcases hne_all with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    obtain ⟨p₀, hp₀S, hp₀min⟩ := S.exists_min_image (fun p ↦ order w (M.1 p.1 p.2)) hSne
    have hp₀_ne : M.1 p₀.1 p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀S).2
    have hmin_all : ∀ i j, order w (M.1 p₀.1 p₀.2) ≤ order w (M.1 i j) := fun i j ↦ by
      by_cases hij : M.1 i j = 0
      · rw [hij, (order w).map_zero]; exact le_top
      · exact hp₀min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    let σL : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 p₀.1
    let σR : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 p₀.2
    let PL := permMat σL
    let PR := permMat σR
    have hPL_inv : PL * PL = 1 := permMat_mul_self_of_invol (Equiv.swap_apply_self 0 p₀.1)
    have hPR_inv : PR * PR = 1 := permMat_mul_self_of_invol (Equiv.swap_apply_self 0 p₀.2)
    let PLu : Matrix.GeneralLinearGroup (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      ⟨PL, PL, hPL_inv, hPL_inv⟩
    let PRu : Matrix.GeneralLinearGroup (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      ⟨PR, PR, hPR_inv, hPR_inv⟩
    have hPL_reg : IsGLRegularAt w PLu.1 :=
      ⟨PLu, rfl, isRegularAt_permMat w σL, isRegularAt_permMat w σL⟩
    have hPR_reg : IsGLRegularAt w PRu.1 :=
      ⟨PRu, rfl, isRegularAt_permMat w σR, isRegularAt_permMat w σR⟩
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ) := PL * M.1 * PR
    have hM₁_entry : ∀ i j, M₁ i j = M.1 (σL i) (σR j) := fun i j ↦
      permMat_mul_mul_permMat (Equiv.swap_apply_self 0 p₀.2) M.1 i j
    have hM₁_00_ne : M₁ 0 0 ≠ 0 := by
      rw [hM₁_entry]; simpa [σL, σR] using hp₀_ne
    have hM₁_min : ∀ i j, order w (M₁ 0 0) ≤ order w (M₁ i j) := fun i j ↦ by
      rw [hM₁_entry, hM₁_entry]; simpa [σL, σR] using hmin_all (σL i) (σR j)
    let c : Fin (m + 1) → MeromorphicFunction ℂ := fun i ↦ -(M₁ i 0 / M₁ 0 0)
    have hc_reg : ∀ i, 0 ≤ order w (c i) := fun i ↦
      order_neg_div_nonneg hM₁_00_ne (hM₁_min i 0)
    let EL : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then c i else 0
    have hEL_reg : IsGLRegularAt w EL := by
      refine isGLRegularAt_of_lowerUnitriangular ?_ ⟨fun i ↦ by simp [EL], fun i j hij ↦ ?_⟩
      · intro i j; dsimp [EL]; split_ifs
        · simp
        · exact hc_reg i
        · simp
      · have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact not_lt_zero hij
        simp [EL, hne, hj0]
    let M₂ := EL * M₁
    have hM₂_0 : ∀ j, M₂ 0 j = M₁ 0 j := fun j ↦ by
      dsimp only [M₂]
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [EL]
      · intro k _ hk0; simp [EL, hk0.symm, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hM₂_i : ∀ i, i ≠ 0 → ∀ j, M₂ i j = c i * M₁ 0 j + M₁ i j := fun i hi0 j ↦ by
      dsimp only [M₂]
      rw [Matrix.mul_apply, Finset.sum_eq_add 0 i hi0.symm]
      · simp [EL, hi0]
      · intro k _ ⟨hk0, hki⟩; simp [EL, Ne.symm hki, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
      · intro h; exact absurd (Finset.mem_univ i) h
    have hM₂_col0 : ∀ i, i ≠ 0 → M₂ i 0 = 0 := fun i hi0 ↦ by
      rw [hM₂_i i hi0 0]
      simp [c, div_mul_cancel₀ _ hM₁_00_ne]
    let d : Fin (m + 1) → MeromorphicFunction ℂ := fun j ↦ -(M₁ 0 j / M₁ 0 0)
    have hd_reg : ∀ j, 0 ≤ order w (d j) := fun j ↦
      order_neg_div_nonneg hM₁_00_ne (hM₁_min 0 j)
    let ER : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then d j else 0
    have hER_reg : IsGLRegularAt w ER := by
      refine isGLRegularAt_of_upperUnitriangular ?_ ⟨fun i ↦ by simp [ER], fun i j hij ↦ ?_⟩
      · intro i j; dsimp [ER]; split_ifs
        · simp
        · exact hd_reg j
        · simp
      · have hne : i ≠ j := ne_of_gt hij
        have hi0 : i ≠ 0 := by intro h0; subst h0; exact not_lt_zero hij
        simp [ER, hne, hi0]
    let M₃ := M₂ * ER
    have hM₃_00 : M₃ 0 0 = M₁ 0 0 := by
      dsimp only [M₃]
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [ER, hM₂_0]
      · intro k _ hk0; simp [ER, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hM₃_col0 : ∀ i, i ≠ 0 → M₃ i 0 = 0 := fun i hi0 ↦ by
      dsimp only [M₃]
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [ER, hM₂_col0 i hi0]
      · intro k _ hk0; simp [ER, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hM₃_row0 : ∀ j, j ≠ 0 → M₃ 0 j = 0 := fun j hj0 ↦ by
      dsimp only [M₃]
      rw [Matrix.mul_apply, Finset.sum_eq_add 0 j hj0.symm]
      · simp [ER, hj0.symm, hM₂_0, d, mul_div_cancel₀ _ hM₁_00_ne]
      · intro k _ ⟨hk0, hkj⟩; simp [ER, hkj, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
      · intro h; exact absurd (Finset.mem_univ j) h
    let k₀ : ℤ := (order w (M₁ 0 0)).untop ((order w).ne_top_iff.mpr hM₁_00_ne)
    have hk₀_eq : order w (M₁ 0 0) = (k₀ : WithTop ℤ) := (WithTop.coe_untop _ _).symm
    let πw : MeromorphicFunction ℂ := planeCoordinate - algebraMap ℂ (MeromorphicFunction ℂ) w
    have hπw_ord : order w πw = ((1 : ℤ) : WithTop ℤ) := by
      simpa [πw] using order_planeCoordinate_sub_algebraMap w w
    let u : MeromorphicFunction ℂ := M₁ 0 0 * (πw ^ k₀)⁻¹
    have hu_ord : order w u = 0 := by
      dsimp only [u]
      rw [(order w).map_mul, AddValuation.map_inv, order_zpow w hπw_ord, hk₀_eq, mul_one]
      change ((k₀ : ℤ) : WithTop ℤ) + ((-k₀ : ℤ) : WithTop ℤ) = 0
      rw [← WithTop.coe_add, add_neg_cancel]
      rfl
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, (order w).map_zero] at hu_ord; exact WithTop.top_ne_zero hu_ord
    have hπw_ne : πw ≠ 0 := planeCoordinate_sub_algebraMap_ne_zero w
    have hM₃_00_fact : u⁻¹ * M₃ 0 0 = πw ^ k₀ := by
      rw [hM₃_00]; dsimp only [u]; field_simp [hu_ne, hM₁_00_ne, zpow_ne_zero k₀ hπw_ne]
    let D0 : Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      Matrix.diagonal (Fin.cons u⁻¹ fun _ ↦ 1)
    have hD0_reg : IsGLRegularAt w D0 := by
      refine isGLRegularAt_diagonal fun i ↦ ?_
      refine Fin.cases ?_ (fun _ ↦ by simp) i
      simp [AddValuation.map_inv, hu_ord]
    let M₄ := D0 * M₃
    have hM₄_00 : M₄ 0 0 = πw ^ k₀ := by
      simp [M₄, D0, hM₃_00_fact]
    have hM₄_col0 : ∀ i : Fin m, M₄ i.succ 0 = 0 := fun i ↦ by
      simp [M₄, D0, hM₃_col0 i.succ (Fin.succ_ne_zero i)]
    have hM₄_row0 : ∀ j : Fin m, M₄ 0 j.succ = 0 := fun j ↦ by
      simp [M₄, D0, hM₃_row0 j.succ (Fin.succ_ne_zero j)]
    let M' : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
      Matrix.of fun i j ↦ M₄ i.succ j.succ
    rcases hEL_reg with ⟨ELu, hELeq, hELr, hELi⟩
    rcases hER_reg with ⟨ERu, hEReq, hERr, hERi⟩
    rcases hD0_reg with ⟨D0u, hD0eq, hD0r, hD0i⟩
    have hM₄_eq : M₄ = (D0u * ELu * PLu * M * PRu * ERu).1 := by
      simp only [Units.val_mul, hD0eq, hELeq, hEReq, M₄, M₃, M₂, M₁, PLu, PRu, Matrix.mul_assoc]
    have hM₄_unit : IsUnit M₄ := by rw [hM₄_eq]; exact Units.isUnit _
    have hM'_unit : IsUnit M' := by
      have hdet₄ : M₄.det = πw ^ k₀ * M'.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have htail : ∑ i : Fin m,
            (-1 : MeromorphicFunction ℂ) ^ (i.succ : ℕ) * M₄ 0 i.succ *
              (M₄.submatrix Fin.succ i.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hM₄_row0 i, mul_zero, zero_mul]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM₄_00]
        congr 1
      have hdet₄_ne : M₄.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M₄).mp hM₄_unit).ne_zero
      rw [hdet₄] at hdet₄_ne
      exact (Matrix.isUnit_iff_isUnit_det M').mpr
        (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet₄_ne))
    obtain ⟨L', R', k', hL'_reg, hR'_reg, hM'_eq⟩ := exists_diag_factor_at w hM'_unit.unit
    let liftM : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) →
        Matrix (Fin (m + 1)) (Fin (m + 1)) (MeromorphicFunction ℂ) := fun X ↦
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ X i' j') j) i
    have hlift_mul : ∀ X Y, liftM (X * Y) = liftM X * liftM Y := fun X Y ↦ by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftM]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftM]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftM]
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftM, Matrix.mul_apply]
    have hlift_one : liftM 1 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [liftM]
      · simp [liftM, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      · simp [liftM, Matrix.one_apply, Fin.succ_ne_zero]
      · simp [liftM, Matrix.one_apply, Fin.succ_inj]
    have hlift_reg : ∀ X, IsRegularAt w X → IsRegularAt w (liftM X) := fun X hX i j ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [liftM]
      · simp [liftM]
      · simp [liftM]
      · simpa [liftM] using hX i' j'
    have hlift_gl : ∀ (U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)),
        IsGLRegularAt w U.1 → IsGLRegularAt w (liftM U.1) := fun U hU ↦ by
      rcases hU with ⟨V, hVU, hV, hVi⟩
      have hEq : V = U := Units.ext hVU
      subst hEq
      refine ⟨⟨liftM V.1, liftM (V⁻¹).1,
        by rw [← hlift_mul, Units.mul_inv, hlift_one],
        by rw [← hlift_mul, Units.inv_mul, hlift_one]⟩,
        rfl, hlift_reg _ hV, hlift_reg _ hVi⟩
    let L1u : Matrix.GeneralLinearGroup (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      ⟨liftM L'.1, liftM (L'⁻¹).1,
        by rw [← hlift_mul, Units.mul_inv, hlift_one],
        by rw [← hlift_mul, Units.inv_mul, hlift_one]⟩
    let R1u : Matrix.GeneralLinearGroup (Fin (m + 1)) (MeromorphicFunction ℂ) :=
      ⟨liftM R'.1, liftM (R'⁻¹).1,
        by rw [← hlift_mul, Units.mul_inv, hlift_one],
        by rw [← hlift_mul, Units.inv_mul, hlift_one]⟩
    let k : Fin (m + 1) → ℤ := Fin.cons k₀ k'
    have hM₄_fact : M₄ = L1u.1 * Matrix.diagonal (fun i ↦ πw ^ (k i)) * R1u.1 := by
      apply Matrix.ext
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hM₄_00, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L1u, R1u, liftM, Matrix.mul_apply, Fin.sum_univ_succ, k]
      · rw [hM₄_row0 j', Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L1u, R1u, liftM, Matrix.mul_apply, Fin.sum_univ_succ,
          fun r : Fin m ↦ (Fin.succ_ne_zero r).symm]
      · rw [hM₄_col0 i', Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L1u, R1u, liftM, Matrix.mul_apply, Fin.sum_univ_succ]
      · have hij := congrArg
          (fun X : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ↦ X i' j') hM'_eq
        change M₄ i'.succ j'.succ =
          (L'.1 * Matrix.diagonal (fun r ↦ πw ^ (k' r)) * R'.1) i' j' at hij
        rw [hij]
        simp only [L1u, R1u, liftM, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
          Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add, zero_mul, k, Fin.cons_succ,
          Matrix.diagonal_apply, Fin.succ_inj]
    let Lfinal := PLu⁻¹ * ELu⁻¹ * D0u⁻¹ * L1u
    let Rfinal := R1u * ERu⁻¹ * PRu⁻¹
    have hLfinal_reg : IsGLRegularAt w Lfinal.1 :=
      isGLRegularAt_mul
        (isGLRegularAt_mul
          (isGLRegularAt_mul (isGLRegularAt_inv hPL_reg)
            (isGLRegularAt_inv ⟨ELu, rfl, hELr, hELi⟩))
          (isGLRegularAt_inv ⟨D0u, rfl, hD0r, hD0i⟩))
        (hlift_gl L' hL'_reg)
    have hRfinal_reg : IsGLRegularAt w Rfinal.1 :=
      isGLRegularAt_mul
        (isGLRegularAt_mul (hlift_gl R' hR'_reg)
          (isGLRegularAt_inv ⟨ERu, rfl, hERr, hERi⟩))
        (isGLRegularAt_inv hPR_reg)
    refine ⟨Lfinal, Rfinal, k, hLfinal_reg, hRfinal_reg, ?_⟩
    have hM_eq_units : M = (PLu⁻¹ * ELu⁻¹ * D0u⁻¹) * (D0u * ELu * PLu * M * PRu * ERu) *
        (ERu⁻¹ * PRu⁻¹) := by
      group
    have hM_val := congrArg Units.val hM_eq_units
    rw [Units.val_mul, Units.val_mul, ← hM₄_eq, hM₄_fact] at hM_val
    simpa only [Lfinal, Rfinal, Units.val_mul, Matrix.mul_assoc] using hM_val

theorem isUpperUnitriangular_inv {m : ℕ}
    {U : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ)}
    (hU : IsUpperUnitriangular U.1) : IsUpperUnitriangular (U⁻¹).1 := by
  have hrec : ∀ (k : ℕ) (i j : Fin m), j.1 ≤ k →
      (j < i → (U⁻¹).1 i j = 0) ∧ (j = i → (U⁻¹).1 i j = 1) := by
    intro k
    induction k with
    | zero =>
      intro i j hj
      have hj0 : j.1 = 0 := Nat.eq_zero_of_le_zero hj
      have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ↦ M i j)
        (Units.inv_mul U)
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      have hsum : ∑ r : Fin m, (U⁻¹).1 i r * U.1 r j = (U⁻¹).1 i j := by
        rw [Finset.sum_eq_single j]
        · rw [hU.1 j, mul_one]
        · intro r _ hrj
          have hlt : j < r := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hrj.symm
          rw [hU.2 r j hlt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum] at hmul
      refine ⟨fun hji ↦ ?_, fun hji ↦ ?_⟩
      · simpa [ne_of_gt hji] using hmul
      · simpa [hji.symm] using hmul
    | succ k ih =>
      intro i j hj
      have hcommon : j ≤ i → (U⁻¹).1 i j = if i = j then 1 else 0 := fun hji ↦ by
        have hmul := congrArg (fun M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ↦ M i j)
          (Units.inv_mul U)
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        have hsum : ∑ r : Fin m, (U⁻¹).1 i r * U.1 r j = (U⁻¹).1 i j := by
          rw [Finset.sum_eq_single j]
          · rw [hU.1 j, mul_one]
          · intro r _ hrj
            rcases lt_or_gt_of_ne hrj with hlt | hgt
            · have hrk : r.1 ≤ k := by omega
              have hri : r < i := lt_of_lt_of_le hlt hji
              rw [(ih i r hrk).1 hri, zero_mul]
            · rw [hU.2 r j hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rwa [hsum] at hmul
      refine ⟨fun hji ↦ ?_, fun hji ↦ ?_⟩
      · simpa [ne_of_gt hji] using hcommon (le_of_lt hji)
      · simpa [hji.symm] using hcommon (le_of_eq hji)
  exact ⟨fun i ↦ (hrec i.1 i i le_rfl).2 rfl, fun i j hij ↦ (hrec j.1 i j le_rfl).1 hij⟩

private lemma order_pos_sum {ι : Type*} (s : Finset ι) {w : ℂ}
    {f : ι → MeromorphicFunction ℂ} (hf : ∀ i ∈ s, 0 < order w (f i)) :
    0 < order w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact lt_of_lt_of_le (lt_min h1 h2) ((order w).map_add _ _)

private lemma exists_pivot_order_zero {m : ℕ} {w : ℂ}
    {M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)}
    (hM : IsGLRegularAt w M) (k : ℕ) (hk : k < m)
    (hlow : ∀ i j : Fin m, j.1 < k → j < i → M i j = 0) :
    ∃ i₀ : Fin m, (⟨k, hk⟩ : Fin m) ≤ i₀ ∧ order w (M i₀ ⟨k, hk⟩) = 0 := by
  have hreg : IsRegularAt w M := by rcases hM with ⟨U, rfl, hU, _⟩; exact hU
  by_contra hnone
  push Not at hnone
  have hpos_col : ∀ i : Fin m, (⟨k, hk⟩ : Fin m) ≤ i → 0 < order w (M i ⟨k, hk⟩) := fun i hi ↦
    lt_of_le_of_ne (hreg i ⟨k, hk⟩) (Ne.symm (hnone i hi))
  have hdet_pos : 0 < order w M.det := by
    rw [Matrix.det_apply]
    refine order_pos_sum Finset.univ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, (order w).map_mul]
    have hsign : order w ((Equiv.Perm.sign σ : ℤ) : MeromorphicFunction ℂ) = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, zero_add]
    by_cases hbad : ∃ j : Fin m, j.1 < k ∧ j < σ j
    · rcases hbad with ⟨j, hjk, hlt⟩
      have h0 : ∏ r : Fin m, M (σ r) r = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hlow (σ j) j hjk hlt)
      rw [h0, (order w).map_zero]
      exact WithTop.coe_lt_top 0
    · push Not at hbad
      let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < k)
      have hmaps : Set.MapsTo σ (S : Set (Fin m)) (S : Set (Fin m)) := by
        intro j hj
        have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
        have hle : σ j ≤ j := hbad j hjk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hle hjk⟩
      have hbij : Set.SurjOn σ (S : Set (Fin m)) (S : Set (Fin m)) :=
        Finset.surjOn_of_injOn_of_card_le σ hmaps σ.injective.injOn le_rfl
      have hσk_ge : (⟨k, hk⟩ : Fin m) ≤ σ ⟨k, hk⟩ := by
        by_contra hlt
        have hmemS : σ ⟨k, hk⟩ ∈ (S : Set (Fin m)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
        obtain ⟨j, hjS, hσj⟩ := hbij hmemS
        have hjk : j.1 < k := (Finset.mem_filter.mp hjS).2
        have hj_eq : j = ⟨k, hk⟩ := σ.injective hσj
        rw [hj_eq] at hjk
        exact lt_irrefl k hjk
      rw [order_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
      have h1 : 0 < order w (M (σ ⟨k, hk⟩) ⟨k, hk⟩) := hpos_col (σ ⟨k, hk⟩) hσk_ge
      have h2 : 0 ≤ ∑ r ∈ Finset.univ.erase (⟨k, hk⟩ : Fin m), order w (M (σ r) r) :=
        Finset.sum_nonneg fun r _ ↦ hreg (σ r) r
      exact add_pos_of_pos_of_nonneg h1 h2
  have hdet0 := order_det_eq_zero_of_isGLRegularAt hM
  rw [hdet0] at hdet_pos
  exact lt_irrefl 0 hdet_pos

/-- Unitriangular factorization of a locally GL-regular matrix over $\mathcal{O}_w$:
$R = D \cdot \prod_{r=0}^{2m} E_r$, where $D$ is diagonal with order-$0$ entries and each $E_r$ is
regular at $w$ and upper-unitriangular for even $r$, lower-unitriangular for odd $r$. -/
theorem exists_unitriangular_factor_at {m : ℕ} (w : ℂ)
    (R : Matrix.GeneralLinearGroup (Fin m) (MeromorphicFunction ℂ))
    (hR : IsGLRegularAt w R.1) :
    ∃ (d : Fin m → MeromorphicFunction ℂ)
      (E : Fin (2 * m + 1) → Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)),
      (∀ i, order w (d i) = 0) ∧
      (∀ r, IsRegularAt w (E r)) ∧
      (∀ r, Even r.1 → IsUpperUnitriangular (E r)) ∧
      (∀ r, Odd r.1 → IsLowerUnitriangular (E r)) ∧
      R.1 = Matrix.diagonal d * (List.ofFn E).prod := by
  have helim : ∀ k : ℕ, k ≤ m →
      ∃ (M : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ))
        (pairs : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ×
          Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ))),
        pairs.length = k ∧
        (∀ p ∈ pairs, IsRegularAt w p.1 ∧ IsLowerUnitriangular p.1 ∧
          IsRegularAt w p.2 ∧ IsUpperUnitriangular p.2) ∧
        IsGLRegularAt w M ∧
        M = (pairs.flatMap fun p ↦ [p.1, p.2]).prod * (R⁻¹).1 ∧
        (∀ i j : Fin m, j.1 < k → j < i → M i j = 0) ∧
        (∀ j : Fin m, j.1 < k → order w (M j j) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(R⁻¹).1, [], rfl, by simp, isGLRegularAt_inv hR, by simp,
        fun _ _ h ↦ False.elim (Nat.not_lt_zero _ h),
        fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      intro hkm
      obtain ⟨M, pairs, hlen, hpairs, hM_gl, hM_eq, hM_low, hM_diag⟩ := ih (Nat.le_of_succ_le hkm)
      have hM_reg : IsRegularAt w M := by rcases hM_gl with ⟨U, rfl, hU, _⟩; exact hU
      let j₀ : Fin m := ⟨k, hkm⟩
      obtain ⟨i₀, hi₀_ge, hi₀_ord⟩ := exists_pivot_order_zero hM_gl k hkm hM_low
      let cup : MeromorphicFunction ℂ := if order w (M j₀ j₀) = 0 then 0 else 1
      have hcup_reg : 0 ≤ order w cup := by
        dsimp [cup]; split_ifs <;> simp
      let Uk : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
        Matrix.of fun i j ↦ if i = j then 1 else if i = j₀ ∧ j = i₀ then cup else 0
      have hUk_reg : IsRegularAt w Uk := fun i j ↦ by
        dsimp [Uk]; split_ifs
        · simp
        · exact hcup_reg
        · simp
      have hUk_up : IsUpperUnitriangular Uk := by
        refine ⟨fun i ↦ by simp [Uk], fun i j hji ↦ ?_⟩
        have hne : i ≠ j := ne_of_gt hji
        have hnot : ¬ (i = j₀ ∧ j = i₀) := by
          rintro ⟨rfl, rfl⟩
          exact not_lt_of_ge hi₀_ge hji
        simp [Uk, hne, hnot]
      have hUk_gl : IsGLRegularAt w Uk := isGLRegularAt_of_upperUnitriangular hUk_reg hUk_up
      let N := Uk * M
      have hN_gl : IsGLRegularAt w N := isGLRegularAt_mul hUk_gl hM_gl
      have hN_reg : IsRegularAt w N := by
        rcases hN_gl with ⟨U, hUeq, hU, _⟩; rwa [← hUeq]
      have hN_row_ne : ∀ i, i ≠ j₀ → ∀ j, N i j = M i j := fun i hi j ↦ by
        dsimp only [N]
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [Uk]
        · intro r _ hri; simp [Uk, hri.symm, hi]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hN_row_j₀ : ∀ j, N j₀ j = if j₀ = i₀ then M j₀ j else M j₀ j + cup * M i₀ j :=
        fun j ↦ by
        dsimp only [N]
        by_cases hji : j₀ = i₀
        · rw [ite_eq_left hji, Matrix.mul_apply, Finset.sum_eq_single j₀]
          · simp [Uk]
          · intro r _ hrj₀
            have hne_i : r ≠ i₀ := fun h ↦ hrj₀ (h.trans hji.symm)
            simp [Uk, hrj₀.symm, hne_i]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [ite_eq_right hji, Matrix.mul_apply, Finset.sum_eq_add j₀ i₀ hji]
          · simp [Uk, hji]
          · intro r _ ⟨hr1, hr2⟩
            simp [Uk, hr1.symm, hr2]
          · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro h; exact absurd (Finset.mem_univ i₀) h
      have hN_j₀_ord : order w (N j₀ j₀) = 0 := by
        rw [hN_row_j₀ j₀]
        split_ifs with hji
        · simpa [j₀, ← hji] using hi₀_ord
        · dsimp [cup]
          split_ifs with h0
          · simpa using h0
          · have hpos : 0 < order w (M j₀ j₀) := lt_of_le_of_ne (hM_reg j₀ j₀) (Ne.symm h0)
            simpa using order_unit_of_add_gt hpos hi₀_ord
      have hN_j₀_ne : N j₀ j₀ ≠ 0 := by
        intro h0; rw [h0, (order w).map_zero] at hN_j₀_ord; exact WithTop.top_ne_zero hN_j₀_ord
      have hN_low : ∀ i j : Fin m, j.1 < k → j < i → N i j = 0 := fun i j hjk hij ↦ by
        by_cases hi : i = j₀
        · rw [hi, hN_row_j₀ j]
          have hij' : j < j₀ := by rwa [← hi]
          have h1 : M j₀ j = 0 := hM_low j₀ j hjk hij'
          have h2 : M i₀ j = 0 := hM_low i₀ j hjk (lt_of_lt_of_le hij' hi₀_ge)
          split_ifs <;> simp [h1, h2]
        · rw [hN_row_ne i hi j]; exact hM_low i j hjk hij
      have hN_diag : ∀ j : Fin m, j.1 < k → order w (N j j) = 0 := fun j hjk ↦ by
        have hjne : j ≠ j₀ := fun h ↦ by rw [h] at hjk; exact lt_irrefl k hjk
        rw [hN_row_ne j hjne j]; exact hM_diag j hjk
      let Lk : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
        Matrix.of fun i j ↦
          if i = j then 1 else if j = j₀ ∧ j₀ < i then -(N i j₀ / N j₀ j₀) else 0
      have hLk_reg : IsRegularAt w Lk := fun i j ↦ by
        dsimp [Lk]; split_ifs with h1 h2
        · simp
        · rw [AddValuation.map_neg, AddValuation.map_div, hN_j₀_ord, sub_zero]
          exact hN_reg i j₀
        · simp
      have hLk_low : IsLowerUnitriangular Lk := by
        refine ⟨fun i ↦ by simp [Lk], fun i j hij ↦ ?_⟩
        have hne : i ≠ j := ne_of_lt hij
        have hnot : ¬ (j = j₀ ∧ j₀ < i) := by
          rintro ⟨rfl, hlt⟩
          exact lt_asymm hij hlt
        simp [Lk, hne, hnot]
      have hLk_gl : IsGLRegularAt w Lk := isGLRegularAt_of_lowerUnitriangular hLk_reg hLk_low
      let M' := Lk * N
      have hM'_row_le : ∀ i, i ≤ j₀ → ∀ j, M' i j = N i j := fun i hi j ↦ by
        dsimp only [M']
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [Lk]
        · intro r _ hri
          have hnot : ¬ (r = j₀ ∧ j₀ < i) := fun h ↦ not_lt_of_ge hi h.2
          simp [Lk, hri.symm, hnot]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hM'_row_gt : ∀ i, j₀ < i → ∀ j,
          M' i j = -(N i j₀ / N j₀ j₀) * N j₀ j + N i j := fun i hi j ↦ by
        dsimp only [M']
        have hne : j₀ ≠ i := ne_of_lt hi
        rw [Matrix.mul_apply, Finset.sum_eq_add j₀ i hne]
        · simp [Lk, hne.symm, hi]
        · intro r _ ⟨hr1, hr2⟩
          have hnot : ¬ (r = j₀ ∧ j₀ < i) := fun h ↦ hr1 h.1
          simp [Lk, hr2.symm, hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro h; exact absurd (Finset.mem_univ i) h
      refine ⟨M', (Lk, Uk) :: pairs, by simp [hlen], ?_, isGLRegularAt_mul hLk_gl hN_gl, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hLk_reg, hLk_low, hUk_reg, hUk_up⟩
        · exact hpairs p hp'
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.prod_cons,
          M', N, hM_eq, Matrix.mul_assoc]
      · intro i j hjk1 hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hj_eq
        · by_cases hi : i ≤ j₀
          · rw [hM'_row_le i hi j]; exact hN_low i j hjk hij
          · rw [hM'_row_gt i (not_le.mp hi) j]
            have h1 : N j₀ j = 0 := hN_low j₀ j hjk hjk
            have h2 : N i j = 0 := hN_low i j hjk hij
            simp [h1, h2]
        · have hjj₀ : j = j₀ := Fin.ext hj_eq
          subst hjj₀
          rw [hM'_row_gt i hij j₀]
          simp [div_mul_cancel₀ _ hN_j₀_ne]
      · intro j hjk1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk1 with hjk | hj_eq
        · rw [hM'_row_le j (le_of_lt hjk) j]; exact hN_diag j hjk
        · have hjj₀ : j = j₀ := Fin.ext hj_eq
          subst hjj₀
          rw [hM'_row_le j₀ le_rfl j₀]; exact hN_j₀_ord
  obtain ⟨Mm, pairs, hlen, hpairs, hMm_gl, hMm_eq, hMm_low, hMm_diag⟩ := helim m le_rfl
  have hMm_reg : IsRegularAt w Mm := by rcases hMm_gl with ⟨U, rfl, hU, _⟩; exact hU
  let d : Fin m → MeromorphicFunction ℂ := fun i ↦ Mm i i
  have hd_ord : ∀ i, order w (d i) = 0 := fun i ↦ hMm_diag i i.2
  have hd_ne : ∀ i, d i ≠ 0 := fun i h0 ↦ by
    have := hd_ord i; rw [h0, (order w).map_zero] at this; exact WithTop.top_ne_zero this
  let dinv : Fin m → MeromorphicFunction ℂ := fun i ↦ (d i)⁻¹
  have hdinv_ord : ∀ i, order w (dinv i) = 0 := fun i ↦ by
    simp [dinv, AddValuation.map_inv, hd_ord i]
  let D : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := Matrix.diagonal d
  let Dinv : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := Matrix.diagonal dinv
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [dinv, inv_mul_cancel₀ (hd_ne i)]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  let T : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := Dinv * Mm
  have hT_reg : IsRegularAt w T := by
    refine isRegularAt_mul ?_ hMm_reg
    intro i j; by_cases h : i = j
    · subst h; simp [Dinv, hdinv_ord i]
    · simp [Dinv, Matrix.diagonal_apply_ne _ h]
  have hT_up : IsUpperUnitriangular T := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [T, Dinv, dinv, d, inv_mul_cancel₀ (hd_ne i)]
    · simp [T, Dinv, hMm_low i j j.2 hij]
  have hT_gl : IsGLRegularAt w T := isGLRegularAt_of_upperUnitriangular hT_reg hT_up
  rcases hT_gl with ⟨Tu, hTueq, hTureg, hTuinvreg⟩
  have hTu_up : IsUpperUnitriangular Tu.1 := by rwa [hTueq]
  have hTuinv_up : IsUpperUnitriangular (Tu⁻¹).1 := isUpperUnitriangular_inv hTu_up
  let U0 : Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) := D * (Tu⁻¹).1 * Dinv
  have hU0_reg : IsRegularAt w U0 := fun i j ↦ by
    simp only [U0, Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact order_nonneg_mul (order_nonneg_mul (le_of_eq (hd_ord i).symm) (hTuinvreg i j))
      (le_of_eq (hdinv_ord j).symm)
  have hU0_up : IsUpperUnitriangular U0 := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [U0, Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hTuinv_up.1 i, mul_one, mul_inv_cancel₀ (hd_ne i)]
    · simp only [U0, Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hTuinv_up.2 i j hij, mul_zero, zero_mul]
  let Llist : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)) :=
    U0 :: (pairs.flatMap fun p ↦ [p.1, p.2])
  have hLlist_len : Llist.length = 2 * m + 1 := by
    have hflat : ∀ ps : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ×
        Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ)),
        (ps.flatMap fun p ↦ [p.1, p.2]).length = 2 * ps.length := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
        omega
    simp only [Llist, List.length_cons, hflat, hlen]
  let E : Fin (2 * m + 1) → Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) :=
    fun r ↦ Llist.get (r.cast hLlist_len.symm)
  have hofFn : List.ofFn E = Llist := by
    apply List.ext_getElem
    · simp [hLlist_len]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      rfl
  have hflat_props : ∀ (ps : List (Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ) ×
      Matrix (Fin m) (Fin m) (MeromorphicFunction ℂ))),
      (∀ p ∈ ps, IsRegularAt w p.1 ∧ IsLowerUnitriangular p.1 ∧
        IsRegularAt w p.2 ∧ IsUpperUnitriangular p.2) →
      ∀ (k : ℕ) (hk : k < (ps.flatMap fun p ↦ [p.1, p.2]).length),
        let X := (ps.flatMap fun p ↦ [p.1, p.2])[k]'hk
        IsRegularAt w X ∧
        (Even k → IsLowerUnitriangular X) ∧
        (Odd k → IsUpperUnitriangular X) := by
    intro ps
    induction ps with
    | nil =>
      intro _ k hk; simp at hk
    | cons p ps ih =>
      intro hps k hk
      have hp := hps p List.mem_cons_self
      have hps' : ∀ q ∈ ps, _ := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
      match k with
      | 0 =>
        exact ⟨hp.1, fun _ ↦ hp.2.1, fun h ↦ False.elim (by simp at h)⟩
      | 1 =>
        exact ⟨hp.2.2.1, fun h ↦ False.elim (by simp at h), fun _ ↦ hp.2.2.2⟩
      | k + 2 =>
        have hk' : k < (ps.flatMap fun q ↦ [q.1, q.2]).length := by
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at hk
          omega
        have hrec := ih hps' k hk'
        refine ⟨hrec.1, fun hev ↦ hrec.2.1 ?_, fun hodd ↦ hrec.2.2 ?_⟩
        · rcases hev with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
        · rcases hodd with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
  refine ⟨dinv, E, hdinv_ord, ?_, ?_, ?_, ?_⟩
  · intro r
    rcases r with ⟨k, hk⟩
    match k with
    | 0 => simpa [E, Llist] using hU0_reg
    | k + 1 =>
      have hk' : k < (pairs.flatMap fun p ↦ [p.1, p.2]).length := by
        have : k + 1 < Llist.length := hLlist_len.symm ▸ hk
        simpa [Llist] using this
      exact (hflat_props pairs hpairs k hk').1
  · intro r hev
    rcases r with ⟨k, hk⟩
    match k with
    | 0 => simpa [E, Llist] using hU0_up
    | k + 1 =>
      have hk' : k < (pairs.flatMap fun p ↦ [p.1, p.2]).length := by
        have : k + 1 < Llist.length := hLlist_len.symm ▸ hk
        simpa [Llist] using this
      have hodd : Odd k := by
        rw [Nat.even_add_one] at hev
        exact Nat.not_even_iff_odd.mp hev
      exact (hflat_props pairs hpairs k hk').2.2 hodd
  · intro r hodd
    rcases r with ⟨k, hk⟩
    match k with
    | 0 => exact False.elim (by simp at hodd)
    | k + 1 =>
      have hk' : k < (pairs.flatMap fun p ↦ [p.1, p.2]).length := by
        have : k + 1 < Llist.length := hLlist_len.symm ▸ hk
        simpa [Llist] using this
      have hev : Even k := by
        rw [Nat.odd_add_one] at hodd
        exact Nat.not_odd_iff_even.mp hodd
      exact (hflat_props pairs hpairs k hk').2.1 hev
  · rw [hofFn]
    simp only [Llist, List.prod_cons, U0]
    let P := (pairs.flatMap fun p ↦ [p.1, p.2]).prod
    have hTu_P : Tu.1 = Dinv * P * (R⁻¹).1 := by
      rw [hTueq]; dsimp [T]; rw [hMm_eq, Matrix.mul_assoc]
    have hTu_inv : (Tu⁻¹).1 * Tu.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hR_inv : (R⁻¹).1 * R.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc R.1 = 1 * R.1 := (Matrix.one_mul _).symm
      _ = ((Tu⁻¹).1 * Tu.1) * R.1 := by rw [hTu_inv]
      _ = (Tu⁻¹).1 * (Dinv * P * (R⁻¹).1) * R.1 := by rw [hTu_P]
      _ = (Tu⁻¹).1 * Dinv * P * ((R⁻¹).1 * R.1) := by simp only [Matrix.mul_assoc]
      _ = (Tu⁻¹).1 * Dinv * P := by rw [hR_inv, Matrix.mul_one]
      _ = (Dinv * D) * (Tu⁻¹).1 * Dinv * P := by rw [hDinvD, Matrix.one_mul]
      _ = Dinv * (D * (Tu⁻¹).1 * Dinv * P) := by simp only [Matrix.mul_assoc]

end LocalFactorization

end TauCeti.RiemannSurface.MeromorphicFunction
