module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Distortion

/-!
# Exponential Denominator Growth, Dihedral Symmetries, and Concatenation

Theory (under standard Lean axioms) of Dani–Nogueira exponential denominator growth, coordinate
margins, open-cylinder recursion and factor regularity, dihedral $D_8$ cylinder symmetries, and
full prefixes with Dani–Nogueira concatenation (`HurwitzContFract`).

## Main declarations
- `GaussianInt.linfMin`: minimum absolute coordinate $\min(|\mathrm{Re}(a)|, |\mathrm{Im}(a)|)$.
- `HurwitzContFract.psi`: Dani–Nogueira growth base $\psi = \sqrt{(1 + \sqrt{5}) / 2}$.
- `HurwitzContFract.psi_pow_pred_le_norm_convDen`,
  `HurwitzContFract.psi_pow_pred_le_norm_prefixDen`: Dani–Nogueira exponential denominator bounds.
- `HurwitzContFract.openCylinder`, `HurwitzContFract.interior_cylinder_eq_openCylinder`:
  recursive characterization of open Hurwitz cylinders.
- `HurwitzContFract.IsRegularPrefix.subword`: factor regularity of contiguous subwords.
- `HurwitzContFract.mir1G`, `HurwitzContFract.mir2G`, `HurwitzContFract.rotAlt`: dihedral $D_8$
  symmetries of open Hurwitz cylinders and regular prefixes.
- `HurwitzContFract.IsFullPrefix`, `HurwitzContFract.IsFullSeq`: full prefixes and full sequences.
- `HurwitzContFract.isFullPrefix_of_three_le_linfMin_last`,
  `HurwitzContFract.range_append_of_three_le_linfMin`,
  `HurwitzContFract.exists_three_le_linfMin_isFullPrefix_snoc`: Dani–Nogueira concatenation.
-/

@[expose] public section

namespace GaussianInt

open Zsqrtd

/-! ### Minimum coordinate $\ell_\infty$-margin `GaussianInt.linfMin` -/

/-- Minimum absolute coordinate $\min(|\mathrm{Re}(a)|, |\mathrm{Im}(a)|)$ of a Gaussian integer
$a \in \mathbb{Z}[i]$ (`\Pm(a)` in Hurwitz continued-fraction symbolic dynamics). -/
def linfMin (a : GaussianInt) : ℤ := min |a.re| |a.im|

theorem linfMin_def (a : GaussianInt) : a.linfMin = min |a.re| |a.im| := rfl

theorem linfMin_eq_minAbsCoord (a : GaussianInt) : a.linfMin = a.minAbsCoord := rfl

@[simp, grind =] theorem linfMin_zero : linfMin 0 = 0 := by simp [linfMin_def]

@[simp, grind =] theorem linfMin_one : linfMin 1 = 0 := by simp [linfMin_def]

@[simp, grind =] theorem linfMin_neg (a : GaussianInt) : linfMin (-a) = a.linfMin := by
  simp [linfMin_def]

@[simp, grind =] theorem linfMin_star (a : GaussianInt) : linfMin (star a) = a.linfMin := by
  simp [linfMin_def]

theorem linfMin_nonneg (a : GaussianInt) : 0 ≤ a.linfMin :=
  le_min (abs_nonneg a.re) (abs_nonneg a.im)

theorem linfMin_le_abs_re (a : GaussianInt) : a.linfMin ≤ |a.re| := min_le_left _ _

theorem linfMin_le_abs_im (a : GaussianInt) : a.linfMin ≤ |a.im| := min_le_right _ _

theorem linfMin_le_linfNorm (a : GaussianInt) : a.linfMin ≤ a.linfNorm :=
  (linfMin_le_abs_re a).trans (abs_re_le_linfNorm a)

/-- Twice the square of `linfMin` is at most the algebraic norm $\mathrm{Nm}(a)$. -/
theorem two_mul_linfMin_sq_le_norm (a : GaussianInt) : 2 * a.linfMin ^ 2 ≤ a.norm := by
  have hr : a.linfMin ^ 2 ≤ a.re ^ 2 := by
    rw [← sq_abs a.re]; exact pow_le_pow_left₀ (linfMin_nonneg a) (linfMin_le_abs_re a) 2
  have hi : a.linfMin ^ 2 ≤ a.im ^ 2 := by
    rw [← sq_abs a.im]; exact pow_le_pow_left₀ (linfMin_nonneg a) (linfMin_le_abs_im a) 2
  rw [norm_eq_sq_add_sq]; linarith

end GaussianInt

namespace HurwitzContFract

open Complex Filter MeasureTheory Set Topology

/-! ### Dani–Nogueira exponential denominator growth -/

/-- The Dani–Nogueira exponential denominator growth base
$\psi = \sqrt{(1 + \sqrt{5}) / 2} > 1$. -/
noncomputable def psi : ℝ := Real.sqrt ((1 + Real.sqrt 5) / 2)

theorem psi_def : psi = Real.sqrt ((1 + Real.sqrt 5) / 2) := rfl

private lemma sqrt_five_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [sqrt_five_pos]

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [sqrt_five_pos]

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Positivity of `psi`. -/
theorem psi_pos : 0 < psi := by
  rw [psi_def]; exact Real.sqrt_pos.mpr (by linarith [sqrt_five_pos])

/-- Exact square formula `psi ^ 2 = (1 + √5) / 2`. -/
@[simp, grind =] theorem psi_sq : psi ^ 2 = (1 + Real.sqrt 5) / 2 := by
  rw [psi_def, Real.sq_sqrt (by linarith [sqrt_five_pos])]

/-- Strict lower bound `1 < psi`. -/
theorem one_lt_psi : 1 < psi := by
  have hsq : 1 < psi ^ 2 := by rw [psi_sq]; linarith [two_lt_sqrt_five]
  nlinarith [psi_pos]

/-- Quartic golden-ratio identity `psi ^ 4 = psi ^ 2 + 1`. -/
theorem psi_pow_four_eq : psi ^ 4 = psi ^ 2 + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc psi ^ 4 = (psi ^ 2) ^ 2 := by ring
    _ = ((1 + Real.sqrt 5) / 2) ^ 2 := by rw [psi_sq]
    _ = (1 + Real.sqrt 5) / 2 + 1 := by nlinarith [h5]
    _ = psi ^ 2 + 1 := by rw [psi_sq]

private lemma psi_le_sqrt_two : psi ≤ Real.sqrt 2 := by
  rw [psi_def]; exact Real.sqrt_le_sqrt (by linarith [sqrt_five_lt_three])

private lemma psi_sq_le_two_sub_sqrt_two_cube :
    psi ^ 2 ≤ (2 - Real.sqrt 2) * Real.sqrt 2 ^ 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hle : 9 + Real.sqrt 5 ≤ 8 * Real.sqrt 2 := by
    have hsq : (3 * Real.sqrt 5) ^ 2 ≤ (7 : ℝ) ^ 2 := by nlinarith [h5]
    have h35 : 3 * Real.sqrt 5 ≤ 7 := by nlinarith [sqrt_five_pos]
    have hsq2 : (9 + Real.sqrt 5) ^ 2 ≤ (8 * Real.sqrt 2) ^ 2 := by nlinarith [h2, h5, h35]
    nlinarith [Real.sqrt_nonneg 2]
  rw [psi_sq]
  have hcube : (2 - Real.sqrt 2) * Real.sqrt 2 ^ 3 = 4 * Real.sqrt 2 - 4 := by
    calc (2 - Real.sqrt 2) * Real.sqrt 2 ^ 3
        = (2 - Real.sqrt 2) * (Real.sqrt 2 ^ 2 * Real.sqrt 2) := by ring
      _ = 4 * Real.sqrt 2 - 4 := by rw [h2]; nlinarith [h2]
  linarith [hcube]

private lemma psi_pow_pred_le_exp_bound :
    ∀ {n : ℕ}, 3 ≤ n → psi ^ (n - 1) ≤ (2 - Real.sqrt 2) * Real.sqrt 2 ^ n
  | 0, hn | 1, hn | 2, hn => by omega
  | 3, _ => psi_sq_le_two_sub_sqrt_two_cube
  | n + 4, _ => by
    have ih := psi_pow_pred_le_exp_bound (n := n + 3) (by omega)
    calc psi ^ (n + 4 - 1) = psi ^ (n + 3 - 1) * psi := by
          rw [show n + 4 - 1 = (n + 3 - 1) + 1 by omega, pow_succ]
      _ ≤ ((2 - Real.sqrt 2) * Real.sqrt 2 ^ (n + 3)) * Real.sqrt 2 :=
          mul_le_mul ih psi_le_sqrt_two psi_pos.le
            (mul_nonneg (sub_nonneg.mpr sqrt_two_lt_two.le) (by positivity))
      _ = (2 - Real.sqrt 2) * Real.sqrt 2 ^ (n + 4) := by rw [pow_succ]; ring

private lemma exp_bound_le_norm_convDen {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    (2 - Real.sqrt 2) * Real.sqrt 2 ^ n ≤ ‖(convDen z n : ℂ)‖ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod_le : ∀ m : ℕ, ∏ k ∈ Finset.range m, ‖rem z k‖ ≤ ((Real.sqrt 2)⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (norm_le_inv_sqrt_two_of_mem_square (rem_mem_square z m))
        (norm_nonneg _) (by positivity)
  have hprod_le := hprod_le n
  have hprod_pos : 0 < ∏ k ∈ Finset.range n, ‖rem z k‖ :=
    Finset.prod_pos fun k hk ↦ norm_pos_iff.mpr (h k (Finset.mem_range.mp hk))
  have hdenom_ge : Real.sqrt 2 ^ n ≤ ‖(convDen z n : ℂ) + (convPrevDen z n : ℂ) * rem z n‖ := by
    have hinv := inv_anti₀ hprod_pos hprod_le
    rwa [norm_prod_rem_eq h, inv_inv, ← inv_pow, inv_inv] at hinv
  have hdenom_le : ‖(convDen z n : ℂ) + (convPrevDen z n : ℂ) * rem z n‖ ≤
      (1 + (Real.sqrt 2)⁻¹) * ‖(convDen z n : ℂ)‖ := by
    have htri := norm_add_le (convDen z n : ℂ) ((convPrevDen z n : ℂ) * rem z n)
    have hmul : ‖(convPrevDen z n : ℂ) * rem z n‖ ≤
        (Real.sqrt 2)⁻¹ * ‖(convDen z n : ℂ)‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul (norm_le_inv_sqrt_two_of_mem_square (rem_mem_square z n))
        (norm_convPrevDen_lt_norm_convDen h).le (norm_nonneg _) (inv_nonneg.mpr hs2.le)
    linarith
  have h2sub_pos : 0 < 2 - Real.sqrt 2 := sub_pos.mpr sqrt_two_lt_two
  have hmul_id : (2 - Real.sqrt 2) * (1 + (Real.sqrt 2)⁻¹) = 1 := by
    field_simp [hs2.ne']; nlinarith [h2sq]
  have := mul_le_mul_of_nonneg_left (hdenom_ge.trans hdenom_le) h2sub_pos.le
  rwa [← mul_assoc, hmul_id, one_mul] at this

/-- **Dani–Nogueira exponential denominator lower bound**: for every `z : ℂ` and `n ≥ 1` before
termination (`∀ k < n, rem z k ≠ 0`), `psi ^ (n - 1) ≤ ‖(convDen z n : ℂ)‖`. -/
theorem psi_pow_pred_le_norm_convDen {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (h : ∀ k < n, rem z k ≠ 0) :
    psi ^ (n - 1) ≤ ‖(convDen z n : ℂ)‖ := by
  rcases n with _ | _ | _ | m
  · omega
  · simpa using one_le_norm_convDen h
  · have h3 : (3 : ℝ) ≤ ‖(convDen z 2 : ℂ)‖ ^ 2 := by
      rw [norm_toComplex_sq_eq_norm]; exact_mod_cast natCast_succ_le_norm_convDen h
    have hpsi : psi ^ 2 ≤ 3 := by rw [psi_sq]; linarith [sqrt_five_lt_three]
    change psi ^ 1 ≤ ‖(convDen z 2 : ℂ)‖
    rw [pow_one]
    nlinarith [psi_pos, norm_nonneg (convDen z 2 : ℂ)]
  · exact (psi_pow_pred_le_exp_bound (by omega)).trans (exp_bound_le_norm_convDen h)

/-- **Dani–Nogueira exponential denominator lower bound for finite prefixes**: whenever `1 ≤ n`
and `cylinder n a` is nonempty, `psi ^ (n - 1) ≤ ‖(prefixDen n a : ℂ)‖`. -/
theorem psi_pow_pred_le_norm_prefixDen {n : ℕ} {a : Fin n → GaussianInt} (hn : 1 ≤ n)
    (h : (cylinder n a).Nonempty) : psi ^ (n - 1) ≤ ‖(prefixDen n a : ℂ)‖ := by
  obtain ⟨z, hz⟩ := h
  have hdig : (fun i : Fin n ↦ digit z (i.1 + 1)) = a := funext fun i ↦ (hz.2 i).2
  rw [← hdig, ← convDen_eq_prefixDen hz.1]
  exact psi_pow_pred_le_norm_convDen hn fun k hk ↦ (hz.2 ⟨k, hk⟩).1

/-- Exponential denominator lower bound for regular prefixes. -/
theorem IsRegularPrefix.psi_pow_pred_le_norm_prefixDen {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) (hn : 1 ≤ n) : psi ^ (n - 1) ≤ ‖(prefixDen n a : ℂ)‖ :=
  HurwitzContFract.psi_pow_pred_le_norm_prefixDen hn (ha.mono interior_subset)

/-! ### Open-cylinder recursion, factor regularity, and $D_8$ symmetries -/

/-- Recursive open-cylinder characterization `openCylinder n a`:
`openCylinder 0 _ = interior square` and
`openCylinder (n + 1) a =
  {z ∈ interior square | z ≠ 0 ∧ z⁻¹ - a 0 ∈ openCylinder n (Fin.tail a)}`. -/
noncomputable def openCylinder : (n : ℕ) → (Fin n → GaussianInt) → Set ℂ
  | 0, _ => interior square
  | n + 1, a => {z ∈ interior square | z ≠ 0 ∧ z⁻¹ - (a 0 : ℂ) ∈ openCylinder n (Fin.tail a)}

theorem openCylinder_def :
    ∀ (n : ℕ) (a : Fin n → GaussianInt),
      openCylinder n a = match n, a with
        | 0, _ => interior square
        | m + 1, b =>
            {z ∈ interior square | z ≠ 0 ∧ z⁻¹ - (b 0 : ℂ) ∈ openCylinder m (Fin.tail b)} := by
  intro n a; cases n <;> rfl

@[simp, grind =] theorem openCylinder_zero (a : Fin 0 → GaussianInt) :
    openCylinder 0 a = interior square := rfl

@[simp, grind =] theorem openCylinder_cons {n : ℕ} (b : GaussianInt) (a : Fin n → GaussianInt) :
    openCylinder (n + 1) (Fin.cons b a) =
      {z ∈ interior square | z ≠ 0 ∧ z⁻¹ - (b : ℂ) ∈ openCylinder n a} := by
  simp [openCylinder]

theorem openCylinder_succ {n : ℕ} (a : Fin (n + 1) → GaussianInt) :
    openCylinder (n + 1) a =
      {z ∈ interior square | z ≠ 0 ∧ z⁻¹ - (a 0 : ℂ) ∈ openCylinder n (Fin.tail a)} := rfl

theorem isOpen_openCylinder : ∀ (n : ℕ) (a : Fin n → GaussianInt), IsOpen (openCylinder n a)
  | 0, _ => isOpen_interior
  | n + 1, a => by
    rw [openCylinder_succ]
    change IsOpen
      (interior square ∩ {z : ℂ | z ≠ 0 ∧ z⁻¹ - (a 0 : ℂ) ∈ openCylinder n (Fin.tail a)})
    refine isOpen_interior.inter (isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hmem⟩ ↦ ?_)
    have hcont : ContinuousAt (fun w : ℂ ↦ w⁻¹ - (a 0 : ℂ)) z :=
      (continuousAt_inv₀ hz0).sub continuousAt_const
    filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hz0,
      hcont.preimage_mem_nhds ((isOpen_openCylinder n (Fin.tail a)).mem_nhds hmem)]
      with w hw0 hwmem
    exact ⟨hw0, hwmem⟩

/-- Front-prepend characterization of `cylinder (n + 1) (Fin.cons b a)`. -/
theorem cylinder_cons {n : ℕ} (b : GaussianInt) (a : Fin n → GaussianInt) :
    cylinder (n + 1) (Fin.cons b a) =
      {z ∈ square | z ≠ 0 ∧ z⁻¹ - (b : ℂ) ∈ cylinder n a} := by
  ext z; constructor
  · intro hz
    have hzsq : z ∈ square := hz.1
    have h0 := hz.2 0
    simp only [Fin.val_zero, Fin.cons_zero] at h0
    have hz0 : z ≠ 0 := by
      have h0' := h0.1
      rwa [rem_of_mem_square hzsq 0, Function.iterate_zero_apply] at h0'
    have hrb : round z⁻¹ = b := by
      have hd := h0.2
      rwa [digit_succ_of_ne_zero h0.1, rem_of_mem_square hzsq 0, Function.iterate_zero_apply] at hd
    have hT : gaussMap z = z⁻¹ - (b : ℂ) := by rw [gaussMap_of_ne_zero hz0, hrb]
    have hwsq : z⁻¹ - (b : ℂ) ∈ square := hT ▸ gaussMap_mem_square z
    refine ⟨hzsq, hz0, hwsq, fun i ↦ ?_⟩
    have hi := hz.2 i.succ
    simp only [Fin.val_succ, Fin.cons_succ] at hi
    have hrem : rem (z⁻¹ - (b : ℂ)) i.1 = rem z (i.1 + 1) := by
      have h1 : rem z 1 = z⁻¹ - (b : ℂ) := by
        rw [rem_of_mem_square hzsq 1, Function.iterate_one, hT]
      rw [← h1, rem_rem, add_comm]
    have hdig : digit (z⁻¹ - (b : ℂ)) (i.1 + 1) = digit z (i.1 + 2) := by
      rw [← hT, digit_gaussMap hzsq i.1]
    exact ⟨hrem ▸ hi.1, hdig.trans hi.2⟩
  · rintro ⟨hzsq, hz0, hwsq, hwa⟩
    have hrb : round z⁻¹ = b := sub_mem_square_iff_round_eq.mp hwsq
    have hT : gaussMap z = z⁻¹ - (b : ℂ) := by rw [gaussMap_of_ne_zero hz0, hrb]
    have hrem0 : rem z 0 ≠ 0 := by rwa [rem_of_mem_square hzsq 0, Function.iterate_zero_apply]
    refine ⟨hzsq, Fin.cases ?_ (fun i ↦ ?_)⟩
    · simp only [Fin.val_zero, Fin.cons_zero]
      exact ⟨hrem0, by
        rw [digit_succ_of_ne_zero hrem0, rem_of_mem_square hzsq 0, Function.iterate_zero_apply,
          hrb]⟩
    · simp only [Fin.val_succ, Fin.cons_succ]
      have hrem : rem (z⁻¹ - (b : ℂ)) i.1 = rem z (i.1 + 1) := by
        have h1 : rem z 1 = z⁻¹ - (b : ℂ) := by
          rw [rem_of_mem_square hzsq 1, Function.iterate_one, hT]
        rw [← h1, rem_rem, add_comm]
      have hdig : digit (z⁻¹ - (b : ℂ)) (i.1 + 1) = digit z (i.1 + 2) := by
        rw [← hT, digit_gaussMap hzsq i.1]
      exact ⟨hrem ▸ (hwa i).1, hdig.symm.trans (hwa i).2⟩

/-- **Exact recursive characterization of open cylinders**: `interior (cylinder n a) =
openCylinder n a` for all `n` and `a`. -/
theorem interior_cylinder_eq_openCylinder :
    ∀ (n : ℕ) (a : Fin n → GaussianInt), interior (cylinder n a) = openCylinder n a
  | 0, a => by rw [cylinder_zero, openCylinder_zero]
  | n + 1, a => by
    rw [← Fin.cons_self_tail a, cylinder_cons, openCylinder_cons,
      ← interior_cylinder_eq_openCylinder n (Fin.tail a)]
    set b := a 0
    set t := Fin.tail a
    refine subset_antisymm ?_ ?_
    · intro z hz
      have hsub1 : {w ∈ square | w ≠ 0 ∧ w⁻¹ - (b : ℂ) ∈ cylinder n t} ⊆ square := fun _ h ↦ h.1
      have hsq : z ∈ interior square := interior_mono hsub1 hz
      have hz0 : z ≠ 0 := (interior_subset hz).2.1
      refine ⟨hsq, hz0, ?_⟩
      set w₀ := z⁻¹ - (b : ℂ)
      have hw0_add : w₀ + (b : ℂ) ≠ 0 := by simp [w₀, hz0]
      have hcont : ContinuousAt (fun w : ℂ ↦ (w + (b : ℂ))⁻¹) w₀ :=
        (continuousAt_id.add continuousAt_const).inv₀ hw0_add
      have hmem_nhds : (fun w : ℂ ↦ (w + (b : ℂ))⁻¹) ⁻¹'
          {u ∈ square | u ≠ 0 ∧ u⁻¹ - (b : ℂ) ∈ cylinder n t} ∈ 𝓝 w₀ := by
        refine hcont.preimage_mem_nhds ?_
        have heq : (w₀ + (b : ℂ))⁻¹ = z := by simp [w₀]
        rw [heq]
        exact mem_interior_iff_mem_nhds.mp hz
      refine mem_interior_iff_mem_nhds.mpr ?_
      filter_upwards [hmem_nhds,
        (continuousAt_id.add continuousAt_const).eventually
          ((isOpen_ne (x := (0 : ℂ))).mem_nhds hw0_add)] with w hw _
      have hinv : ((w + (b : ℂ))⁻¹)⁻¹ - (b : ℂ) = w := by rw [inv_inv, add_sub_cancel_right]
      exact hinv ▸ hw.2.2
    · refine interior_maximal (fun z ⟨hzsq, hz0, hzw⟩ ↦ ⟨interior_subset hzsq, hz0,
        interior_subset hzw⟩) ?_
      rw [interior_cylinder_eq_openCylinder n t]
      exact openCylinder_cons b t ▸ isOpen_openCylinder (n + 1) (Fin.cons b t)

theorem openCylinder_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    openCylinder (n + 1) (Fin.snoc a b) =
      {z ∈ openCylinder n a | gaussMap^[n] z ∈ interior square ∧ gaussMap^[n] z ≠ 0 ∧
        (gaussMap^[n] z)⁻¹ - (b : ℂ) ∈ interior square} := by
  induction n with
  | zero =>
    ext z
    have hcons : Fin.snoc a b = Fin.cons (α := fun _ ↦ GaussianInt) b Fin.elim0 := by
      funext i; fin_cases i; rfl
    rw [hcons, openCylinder_cons, openCylinder_zero, openCylinder_zero]
    simp only [mem_ofPred_eq, Function.iterate_zero_apply]
    tauto
  | succ n ih =>
    have hcons : Fin.snoc a b = Fin.cons (α := fun _ ↦ GaussianInt) (a 0)
        (Fin.snoc (α := fun _ ↦ GaussianInt) (Fin.tail a) b) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [Fin.snoc]
      · simp only [Fin.cons_succ]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [Fin.snoc]
        · have h1 : (Fin.castSucc k).succ = Fin.castSucc k.succ := rfl
          rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    ext z
    rw [hcons, openCylinder_cons, ih (Fin.tail a), ← Fin.cons_self_tail a, openCylinder_cons]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hzsq, hz0, htail, hg1, hg2, hg3⟩
      have hgz : gaussMap z = z⁻¹ - (a 0 : ℂ) := by
        have hzcyl : z ∈ cylinder (n + 1) (Fin.cons (a 0) (Fin.tail a)) :=
          interior_subset (by
            rw [interior_cylinder_eq_openCylinder, openCylinder_cons]; exact ⟨hzsq, hz0, htail⟩)
        rw [cylinder_cons] at hzcyl
        rw [gaussMap_of_ne_zero hz0, sub_mem_square_iff_round_eq.mp hzcyl.2.2.1]
      rw [Function.iterate_succ_apply, hgz]
      exact ⟨⟨hzsq, hz0, htail⟩, hg1, hg2, hg3⟩
    · rintro ⟨⟨hzsq, hz0, htail⟩, hg1, hg2, hg3⟩
      have hgz : gaussMap z = z⁻¹ - (a 0 : ℂ) := by
        have hzcyl : z ∈ cylinder (n + 1) (Fin.cons (a 0) (Fin.tail a)) :=
          interior_subset (by
            rw [interior_cylinder_eq_openCylinder, openCylinder_cons]; exact ⟨hzsq, hz0, htail⟩)
        rw [cylinder_cons] at hzcyl
        rw [gaussMap_of_ne_zero hz0, sub_mem_square_iff_round_eq.mp hzcyl.2.2.1]
      rw [Function.iterate_succ_apply, hgz] at hg1 hg2 hg3
      exact ⟨hzsq, hz0, ⟨htail, hg1, hg2, hg3⟩⟩

/-- Dropping the first digit preserves regularity (`IsRegularPrefix`). -/
theorem IsRegularPrefix.tail {n : ℕ} {a : Fin (n + 1) → GaussianInt}
    (ha : IsRegularPrefix (n + 1) a) : IsRegularPrefix n (Fin.tail a) := by
  rw [isRegularPrefix_def, interior_cylinder_eq_openCylinder] at ha ⊢
  obtain ⟨z, hz⟩ := ha
  rw [openCylinder_succ] at hz
  exact ⟨z⁻¹ - (a 0 : ℂ), hz.2.2⟩

/-- Dropping the last digit preserves regularity (`IsRegularPrefix`). -/
theorem IsRegularPrefix.init {n : ℕ} {a : Fin (n + 1) → GaussianInt}
    (ha : IsRegularPrefix (n + 1) a) : IsRegularPrefix n (Fin.init a) :=
  isRegularPrefix_of_snoc (Fin.snoc_init_self a ▸ ha)

private lemma isRegularPrefix_congr {n m : ℕ} (h : n = m) {a : Fin n → GaussianInt}
    {b : Fin m → GaussianInt}
    (hab : ∀ (i : ℕ) (h1 : i < n) (h2 : i < m), a ⟨i, h1⟩ = b ⟨i, h2⟩)
    (ha : IsRegularPrefix n a) : IsRegularPrefix m b := by
  subst h
  exact (congrArg (IsRegularPrefix _) (funext fun i ↦ hab i.1 i.2 i.2)).mp ha

private lemma fin_append_lt {n m : ℕ} (a : Fin n → GaussianInt) (b : Fin m → GaussianInt)
    (i : ℕ) (hi : i < n) : Fin.append a b ⟨i, by omega⟩ = a ⟨i, hi⟩ :=
  Fin.append_left a b ⟨i, hi⟩

private lemma fin_append_ge {n m : ℕ} (a : Fin n → GaussianInt) (b : Fin m → GaussianInt)
    (i : ℕ) (hi1 : i < n + m) (hi2 : ¬ i < n) :
    Fin.append a b ⟨i, hi1⟩ = b ⟨i - n, by omega⟩ := by
  have h : (⟨i, hi1⟩ : Fin (n + m)) = Fin.natAdd n ⟨i - n, by omega⟩ := by
    ext; simp only [Fin.val_natAdd]; omega
  rw [h, Fin.append_right]

/-- Prefix regularity for `Fin.append`: if `Fin.append a b` is regular, then `a` is regular. -/
theorem IsRegularPrefix.of_append_left {n m : ℕ} {a : Fin n → GaussianInt}
    {b : Fin m → GaussianInt} (h : IsRegularPrefix (n + m) (Fin.append a b)) :
    IsRegularPrefix n a := by
  induction m with
  | zero =>
    exact isRegularPrefix_congr (Nat.add_zero n) (fun i _ hi2 ↦ fin_append_lt a b i hi2) h
  | succ m ih =>
    have h1 := (isRegularPrefix_congr (Nat.add_assoc n m 1).symm (fun _ _ _ ↦ rfl) h).init
    have hinit : IsRegularPrefix (n + m) (Fin.append a (Fin.init b)) := by
      refine isRegularPrefix_congr rfl (fun i hi1 hi2 ↦ ?_) h1
      dsimp [Fin.init]
      by_cases hi : i < n
      · rw [fin_append_lt a b i hi, fin_append_lt a (Fin.init b) i hi]
      · rw [fin_append_ge a b i (by omega) hi, fin_append_ge a (Fin.init b) i hi2 hi]; rfl
    exact ih hinit

/-- Suffix regularity for `Fin.append`: if `Fin.append a b` is regular, then `b` is regular. -/
theorem IsRegularPrefix.of_append_right {n m : ℕ} {a : Fin n → GaussianInt}
    {b : Fin m → GaussianInt} (h : IsRegularPrefix (n + m) (Fin.append a b)) :
    IsRegularPrefix m b := by
  induction n with
  | zero =>
    exact isRegularPrefix_congr (Nat.zero_add m)
      (fun i hi1 hi2 ↦ fin_append_ge a b i hi1 (by omega)) h
  | succ n ih =>
    have h0 : IsRegularPrefix ((n + m) + 1) (fun i : Fin ((n + m) + 1) ↦
        Fin.append a b ⟨i.1, by omega⟩) :=
      isRegularPrefix_congr (Nat.succ_add n m) (fun _ _ _ ↦ rfl) h
    have htail : IsRegularPrefix (n + m) (Fin.append (Fin.tail a) b) := by
      refine isRegularPrefix_congr rfl (fun i hi1 hi2 ↦ ?_) h0.tail
      dsimp [Fin.tail]
      by_cases hi : i < n
      · rw [fin_append_lt a b (i + 1) (by omega), fin_append_lt (Fin.tail a) b i hi]
        congr 1
      · rw [fin_append_ge a b (i + 1) (by omega) (by omega), fin_append_ge (Fin.tail a) b i hi2 hi]
        congr 1; ext; simp
    exact ih htail

/-- **Factor regularity**: every contiguous subword `fun i : Fin m ↦ a ⟨k + i.1, _⟩` of a regular
prefix `a : Fin n → GaussianInt` (`k + m ≤ n`) is itself regular. -/
theorem IsRegularPrefix.subword {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a)
    (k m : ℕ) (hkm : k + m ≤ n) :
    IsRegularPrefix m (fun i : Fin m ↦ a ⟨k + i.1, by omega⟩) := by
  set r := n - (k + m)
  let u : Fin k → GaussianInt := fun i ↦ a ⟨i.1, by omega⟩
  let v : Fin m → GaussianInt := fun i ↦ a ⟨k + i.1, by omega⟩
  let w : Fin r → GaussianInt := fun i ↦ a ⟨k + m + i.1, by omega⟩
  have hcast : IsRegularPrefix ((k + m) + r) (Fin.append (Fin.append u v) w) := by
    refine isRegularPrefix_congr (by omega : n = (k + m) + r) (fun i hi1 hi2 ↦ ?_) ha
    by_cases h1 : i < k + m
    · rw [fin_append_lt (Fin.append u v) w i h1]
      by_cases h2 : i < k
      · rw [fin_append_lt u v i h2]
      · rw [fin_append_ge u v i h1 h2]; dsimp [v]; congr 1; ext; simp; omega
    · rw [fin_append_ge (Fin.append u v) w i hi2 h1]; dsimp [w]; congr 1; ext; simp; omega
  exact (hcast.of_append_left).of_append_right

/-- Horizontal reflection $\mathrm{Mir}_1(a) = \overline{a}$ on `GaussianInt`. -/
def mir1G (a : GaussianInt) : GaussianInt := star a

/-- Vertical reflection $\mathrm{Mir}_2(a) = -\overline{a}$ on `GaussianInt`. -/
def mir2G (a : GaussianInt) : GaussianInt := -star a

/-- Counterclockwise rotation $\mathrm{Rot}_i(a) = i a = \langle -\mathrm{Im}(a), \mathrm{Re}(a)
\rangle$ on `GaussianInt`. -/
def rotIG (a : GaussianInt) : GaussianInt := ⟨-a.im, a.re⟩

/-- Alternating rotation action on finite Hurwitz prefixes induced by $z \mapsto i z$, given by
$(\mathrm{rotAlt}(a))_k = (-1)^{k + 1} i a_k$. -/
def rotAlt {n : ℕ} (a : Fin n → GaussianInt) : Fin n → GaussianInt :=
  fun i ↦ (-1 : GaussianInt) ^ (i.1 + 1) * rotIG (a i)

theorem mir1G_def (a : GaussianInt) : mir1G a = star a := rfl

theorem mir2G_def (a : GaussianInt) : mir2G a = -star a := rfl

theorem rotIG_def (a : GaussianInt) : rotIG a = ⟨-a.im, a.re⟩ := rfl

theorem rotAlt_def {n : ℕ} (a : Fin n → GaussianInt) :
    rotAlt a = fun i ↦ (-1 : GaussianInt) ^ (i.1 + 1) * rotIG (a i) := rfl

@[simp, grind =] theorem mir1G_mir1G (a : GaussianInt) : mir1G (mir1G a) = a := star_star a

@[simp, grind =] theorem mir2G_mir2G (a : GaussianInt) : mir2G (mir2G a) = a := by
  simp [mir2G_def]

@[simp, grind =] theorem toComplex_mir1G (a : GaussianInt) :
    (mir1G a : ℂ) = starRingEnd ℂ (a : ℂ) := by
  rw [mir1G_def, GaussianInt.toComplex_star]

@[simp, grind =] theorem toComplex_mir2G (a : GaussianInt) :
    (mir2G a : ℂ) = -starRingEnd ℂ (a : ℂ) := by
  rw [mir2G_def, GaussianInt.toComplex_neg, GaussianInt.toComplex_star]

@[simp, grind =] theorem toComplex_rotIG (a : GaussianInt) :
    (rotIG a : ℂ) = Complex.I * (a : ℂ) := by
  apply Complex.ext <;> simp [rotIG_def, GaussianInt.re_toComplex, GaussianInt.im_toComplex]

@[simp, grind =] theorem linfMin_mir1G (a : GaussianInt) : (mir1G a).linfMin = a.linfMin :=
  GaussianInt.linfMin_star a

@[simp, grind =] theorem linfMin_mir2G (a : GaussianInt) : (mir2G a).linfMin = a.linfMin := by
  rw [mir2G_def, GaussianInt.linfMin_neg, GaussianInt.linfMin_star]

@[simp, grind =] theorem linfMin_rotIG (a : GaussianInt) : (rotIG a).linfMin = a.linfMin := by
  simp [GaussianInt.linfMin_def, rotIG_def, min_comm]

private lemma mem_interior_square_conj_iff {z : ℂ} :
    starRingEnd ℂ z ∈ interior square ↔ z ∈ interior square := by
  rw [interior_square, Complex.mem_reProdIm, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
    Set.mem_Ioo, Set.mem_Ioo, Complex.conj_re, Complex.conj_im]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

private lemma mem_interior_square_neg_iff {z : ℂ} :
    -z ∈ interior square ↔ z ∈ interior square := by
  rw [interior_square, Complex.mem_reProdIm, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
    Set.mem_Ioo, Set.mem_Ioo, Complex.neg_re, Complex.neg_im]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma mem_interior_square_mul_I_iff {z : ℂ} :
    Complex.I * z ∈ interior square ↔ z ∈ interior square := by
  rw [interior_square, Complex.mem_reProdIm, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
    Set.mem_Ioo, Set.mem_Ioo, Complex.I_mul_re, Complex.I_mul_im]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩⟩

/-- Negation symmetry of open Hurwitz cylinders: `(- ·) '' interior (cylinder n a) =
interior (cylinder n ((- ·) ∘ a))`. -/
theorem image_neg_interior_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    (fun z : ℂ ↦ -z) '' interior (cylinder n a) = interior (cylinder n ((- ·) ∘ a)) := by
  rw [interior_cylinder_eq_openCylinder, interior_cylinder_eq_openCylinder]
  induction n with
  | zero =>
    ext z; simp only [openCylinder_zero, mem_image]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ mem_interior_square_neg_iff.mpr hw,
      fun hz ↦ ⟨-z, mem_interior_square_neg_iff.mpr hz, neg_neg z⟩⟩
  | succ n ih =>
    ext z
    rw [openCylinder_succ, openCylinder_succ]
    have htail : Fin.tail ((- ·) ∘ a) = (- ·) ∘ Fin.tail a := rfl
    rw [htail, ← ih (Fin.tail a)]
    simp only [mem_image, mem_ofPred_eq, Function.comp_apply, GaussianInt.toComplex_neg]
    constructor
    · rintro ⟨w, ⟨hwsq, hw0, hwt⟩, rfl⟩
      refine ⟨mem_interior_square_neg_iff.mpr hwsq, neg_ne_zero.mpr hw0, w⁻¹ - (a 0 : ℂ), hwt, ?_⟩
      rw [inv_neg]; ring
    · rintro ⟨hzsq, hz0, u, hu, hzu⟩
      refine ⟨-z, ⟨mem_interior_square_neg_iff.mpr hzsq, neg_ne_zero.mpr hz0, ?_⟩, neg_neg z⟩
      have heq : (-z)⁻¹ - (a 0 : ℂ) = u := by
        rw [inv_neg]; linear_combination hzu
      rwa [heq]

/-- **Horizontal reflection symmetry (`\label{prop:hcf-dihedral-symmetry}`, `Propo:Symm`)**:
complex conjugation maps `interior (cylinder n a)` onto `interior (cylinder n (mir1G ∘ a))`. -/
theorem image_conj_interior_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    (starRingEnd ℂ) '' interior (cylinder n a) = interior (cylinder n (mir1G ∘ a)) := by
  rw [interior_cylinder_eq_openCylinder, interior_cylinder_eq_openCylinder]
  induction n with
  | zero =>
    ext z; simp only [openCylinder_zero, mem_image]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ mem_interior_square_conj_iff.mpr hw,
      fun hz ↦ ⟨starRingEnd ℂ z, mem_interior_square_conj_iff.mpr hz, Complex.conj_conj z⟩⟩
  | succ n ih =>
    ext z
    rw [openCylinder_succ, openCylinder_succ]
    have htail : Fin.tail (mir1G ∘ a) = mir1G ∘ Fin.tail a := rfl
    rw [htail, ← ih (Fin.tail a)]
    simp only [mem_image, mem_ofPred_eq, Function.comp_apply, toComplex_mir1G]
    constructor
    · rintro ⟨w, ⟨hwsq, hw0, hwt⟩, rfl⟩
      refine ⟨mem_interior_square_conj_iff.mpr hwsq, (map_ne_zero (starRingEnd ℂ)).mpr hw0,
        w⁻¹ - (a 0 : ℂ), hwt, ?_⟩
      rw [map_sub, map_inv₀]
    · rintro ⟨hzsq, hz0, u, hu, hzu⟩
      refine ⟨starRingEnd ℂ z, ⟨mem_interior_square_conj_iff.mpr hzsq,
        (map_ne_zero (starRingEnd ℂ)).mpr hz0, ?_⟩, Complex.conj_conj z⟩
      have heq : (starRingEnd ℂ z)⁻¹ - (a 0 : ℂ) = u := by
        have := congrArg (starRingEnd ℂ) hzu
        rw [Complex.conj_conj, map_sub, map_inv₀, Complex.conj_conj] at this
        exact this.symm
      rwa [heq]

/-- **Vertical reflection symmetry (`\label{prop:hcf-dihedral-symmetry}`, `Propo:Symm`)**:
`z ↦ -conj z` maps `interior (cylinder n a)` onto `interior (cylinder n (mir2G ∘ a))`. -/
theorem image_neg_conj_interior_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    (fun z : ℂ ↦ -starRingEnd ℂ z) '' interior (cylinder n a) =
      interior (cylinder n (mir2G ∘ a)) := by
  have hcomp : (fun z : ℂ ↦ -starRingEnd ℂ z) '' interior (cylinder n a) =
      (fun z : ℂ ↦ -z) '' ((starRingEnd ℂ) '' interior (cylinder n a)) :=
    (Set.image_image (fun z : ℂ ↦ -z) (starRingEnd ℂ) _).symm
  rw [hcomp, image_conj_interior_cylinder, image_neg_interior_cylinder]
  rfl

/-- **Rotation symmetry of open Hurwitz cylinders**: multiplication by `I` maps
`interior (cylinder n a)` onto `interior (cylinder n (rotAlt a))`. -/
theorem image_mul_I_interior_cylinder (n : ℕ) (a : Fin n → GaussianInt) :
    (fun z : ℂ ↦ Complex.I * z) '' interior (cylinder n a) =
      interior (cylinder n (rotAlt a)) := by
  induction n with
  | zero =>
    rw [interior_cylinder_eq_openCylinder, interior_cylinder_eq_openCylinder]
    ext z; simp only [openCylinder_zero, mem_image]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ mem_interior_square_mul_I_iff.mpr hw,
      fun hz ↦ ⟨-Complex.I * z, by
        have := mem_interior_square_mul_I_iff.mpr hz
        have := mem_interior_square_neg_iff.mpr this
        simpa [neg_mul] using this, by rw [← mul_assoc]; simp⟩⟩
  | succ n ih =>
    have htail : Fin.tail (rotAlt a) = (- ·) ∘ rotAlt (Fin.tail a) := by
      funext i
      simp only [Fin.tail, rotAlt_def, Function.comp_apply, Fin.val_succ]
      rw [show i.1 + 1 + 1 = (i.1 + 1) + 1 from rfl, pow_succ]
      ring
    have ih_neg : (fun z : ℂ ↦ -Complex.I * z) '' interior (cylinder n (Fin.tail a)) =
        interior (cylinder n (Fin.tail (rotAlt a))) := by
      rw [htail, ← image_neg_interior_cylinder, ← ih (Fin.tail a), Set.image_image]
      congr 1; funext z; ring
    rw [interior_cylinder_eq_openCylinder, interior_cylinder_eq_openCylinder,
      openCylinder_succ, openCylinder_succ,
      ← interior_cylinder_eq_openCylinder n (Fin.tail a),
      ← interior_cylinder_eq_openCylinder n (Fin.tail (rotAlt a)), ← ih_neg]
    ext z; simp only [mem_image, mem_ofPred_eq]
    have hrot0 : ((rotAlt a 0 : GaussianInt) : ℂ) = -Complex.I * (a 0 : ℂ) := by
      simp [rotAlt_def]
    rw [hrot0]
    constructor
    · rintro ⟨w, ⟨hwsq, hw0, hwt⟩, rfl⟩
      refine ⟨mem_interior_square_mul_I_iff.mpr hwsq, mul_ne_zero Complex.I_ne_zero hw0,
        w⁻¹ - (a 0 : ℂ), hwt, ?_⟩
      rw [mul_inv, Complex.inv_I]; ring
    · rintro ⟨hzsq, hz0, u, hu, hzu⟩
      refine ⟨-Complex.I * z, ⟨?_, mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0, ?_⟩,
        by rw [← mul_assoc]; simp⟩
      · have := mem_interior_square_mul_I_iff.mpr hzsq
        simpa [neg_mul] using mem_interior_square_neg_iff.mpr this
      · have heq : (-Complex.I * z)⁻¹ - (a 0 : ℂ) = u := by
          rw [mul_inv, inv_neg, Complex.inv_I, neg_neg]
          have hmul := congrArg (Complex.I * ·) hzu.symm
          calc Complex.I * z⁻¹ - (a 0 : ℂ)
              = Complex.I * (z⁻¹ - -Complex.I * (a 0 : ℂ)) := by
                  rw [mul_sub]; simp [← mul_assoc]
            _ = Complex.I * (-Complex.I * u) := hmul
            _ = u := by simp [← mul_assoc]
        rwa [heq]

/-- `mir1G` preserves `IsRegularPrefix`. -/
theorem IsRegularPrefix.mir1 {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    IsRegularPrefix n (mir1G ∘ a) := by
  rw [isRegularPrefix_def, ← image_conj_interior_cylinder]
  exact ha.image _

/-- `mir2G` preserves `IsRegularPrefix`. -/
theorem IsRegularPrefix.mir2 {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    IsRegularPrefix n (mir2G ∘ a) := by
  rw [isRegularPrefix_def, ← image_neg_conj_interior_cylinder]
  exact ha.image _

/-- Negation preserves `IsRegularPrefix`. -/
theorem IsRegularPrefix.neg {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    IsRegularPrefix n ((- ·) ∘ a) := by
  rw [isRegularPrefix_def, ← image_neg_interior_cylinder]
  exact ha.image _

/-- Alternating rotation `rotAlt` preserves `IsRegularPrefix`. -/
theorem IsRegularPrefix.rotAlt {n : ℕ} {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a) :
    IsRegularPrefix n (HurwitzContFract.rotAlt a) := by
  rw [isRegularPrefix_def, ← image_mul_I_interior_cylinder]
  exact ha.image _

/-- Sharpness witness for `rotAlt`: `![⟨-2, 0⟩, ⟨-3, -3⟩]` is regular whereas digitwise
`rotIG ∘ ![⟨-2, 0⟩, ⟨-3, -3⟩]` has empty cylinder (hence is irregular). -/
theorem rotIG_comp_not_isRegularPrefix_witness :
    IsRegularPrefix 2 ![⟨-2, 0⟩, ⟨-3, -3⟩] ∧
      ¬ IsRegularPrefix 2 (rotIG ∘ ![⟨-2, 0⟩, ⟨-3, -3⟩]) := by
  constructor
  · rw [isRegularPrefix_def, interior_cylinder_eq_openCylinder]
    refine ⟨⟨-39 / 85, -3 / 85⟩, ?_⟩
    have hmem : ∀ x y : ℝ, -1 / 2 < x → x < 1 / 2 → -1 / 2 < y → y < 1 / 2 →
        (⟨x, y⟩ : ℂ) ∈ interior square := fun x y hx1 hx2 hy1 hy2 ↦ by
      rw [interior_square, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
      exact ⟨⟨hx1, hx2⟩, hy1, hy2⟩
    have hne : ∀ x y : ℝ, x ≠ 0 → (⟨x, y⟩ : ℂ) ≠ 0 := fun x y hx h ↦
      hx (congrArg Complex.re h)
    have hu1 : (⟨-39 / 85, -3 / 85⟩ : ℂ)⁻¹ - ((⟨-2, 0⟩ : GaussianInt) : ℂ) = ⟨-1 / 6, 1 / 6⟩ := by
      have hmul : (⟨-39 / 85, -3 / 85⟩ : ℂ) * (⟨-2, 0⟩ + ⟨-1 / 6, 1 / 6⟩) = 1 := by
        apply Complex.ext <;> norm_num
      rw [← eq_inv_of_mul_eq_one_right hmul]
      apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]
    have hu2 : (⟨-1 / 6, 1 / 6⟩ : ℂ)⁻¹ - ((⟨-3, -3⟩ : GaussianInt) : ℂ) = 0 := by
      rw [← eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> norm_num :
        (⟨-1 / 6, 1 / 6⟩ : ℂ) * ⟨-3, -3⟩ = 1)]
      apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]
    have htail : Fin.tail (![⟨-2, 0⟩, ⟨-3, -3⟩] : Fin 2 → GaussianInt) = ![⟨-3, -3⟩] := by
      funext i; fin_cases i; rfl
    rw [openCylinder_succ]
    refine ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hne _ _ (by norm_num), ?_⟩
    rw [show (![⟨-2, 0⟩, ⟨-3, -3⟩] : Fin 2 → GaussianInt) 0 = ⟨-2, 0⟩ from rfl, htail, hu1,
      openCylinder_succ]
    refine ⟨hmem _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hne _ _ (by norm_num), ?_⟩
    rw [show (![⟨-3, -3⟩] : Fin 1 → GaussianInt) 0 = ⟨-3, -3⟩ from rfl, hu2,
      show Fin.tail (![⟨-3, -3⟩] : Fin 1 → GaussianInt) = Fin.elim0 from funext fun i ↦ i.elim0,
      openCylinder_zero]
    exact hmem 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro hreg
    obtain ⟨z, hz⟩ := hreg.mono interior_subset
    have hrem0 : rem z 0 ≠ 0 := (hz.2 0).1
    have hrem1 : rem z 1 ≠ 0 := (hz.2 1).1
    have h0 : digit z 1 = ⟨0, -2⟩ := (hz.2 0).2
    have h1 : digit z 2 = ⟨3, -3⟩ := (hz.2 1).2
    have hr1 : rem z 1 = (rem z 0)⁻¹ - ((⟨0, -2⟩ : GaussianInt) : ℂ) := by
      rw [rem_succ, gaussMap_of_ne_zero hrem0, ← digit_succ_of_ne_zero hrem0, h0]
    have hr2 : rem z 2 = (rem z 1)⁻¹ - ((⟨3, -3⟩ : GaussianInt) : ℂ) := by
      rw [rem_succ, gaussMap_of_ne_zero hrem1, ← digit_succ_of_ne_zero hrem1, h1]
    have hre1 : (rem z 1).re = ((rem z 0)⁻¹).re := by
      have h := congrArg Complex.re hr1
      rw [Complex.sub_re, GaussianInt.re_toComplex, Int.cast_zero, sub_zero] at h; exact h
    have him1 : (rem z 1).im = ((rem z 0)⁻¹).im + 2 := by
      have h := congrArg Complex.im hr1
      rw [Complex.sub_im, GaussianInt.im_toComplex, Int.cast_neg, Int.cast_ofNat] at h; linarith
    have hnorm_lt : 1 < ‖(rem z 0)⁻¹ + Complex.I‖ := by
      simpa [sub_neg_eq_add] using
        (im_lt_half_iff_lt_norm_inv_add_I hrem0).mp (mem_square_iff.mp (rem_mem_square z 0)).2.2
    have hnorm_sq : 1 < (rem z 1).re ^ 2 + ((rem z 1).im - 1) ^ 2 := by
      have heq : (rem z 0)⁻¹ + Complex.I =
          Complex.ofReal (rem z 1).re + Complex.ofReal ((rem z 1).im - 1) * Complex.I := by
        apply Complex.ext
        · rw [Complex.add_re, Complex.I_re, add_zero, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, add_zero]
          exact hre1.symm
        · rw [Complex.add_im, Complex.I_im, Complex.add_im, Complex.ofReal_im, zero_add,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero]
          linarith [him1]
      have hns : 1 < Complex.normSq ((rem z 0)⁻¹ + Complex.I) := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ((rem z 0)⁻¹ + Complex.I)]
      rw [heq, Complex.normSq_apply] at hns; simpa [pow_two] using hns
    have hr2_sq := mem_square_iff.mp (rem_mem_square z 2)
    have hinv1_re : 5 / 2 ≤ ((rem z 1)⁻¹).re ∧ ((rem z 1)⁻¹).re < 7 / 2 := by
      have h := congrArg Complex.re hr2
      rw [Complex.sub_re, GaussianInt.re_toComplex] at h; push_cast at h
      exact ⟨by linarith [hr2_sq.1.1], by linarith [hr2_sq.1.2]⟩
    have hinv1_im : -7 / 2 ≤ ((rem z 1)⁻¹).im ∧ ((rem z 1)⁻¹).im < -5 / 2 := by
      have h := congrArg Complex.im hr2
      rw [Complex.sub_im, GaussianInt.im_toComplex] at h; push_cast at h
      exact ⟨by linarith [hr2_sq.2.1], by linarith [hr2_sq.2.2]⟩
    have hns_pos : 0 < Complex.normSq (rem z 1)⁻¹ := Complex.normSq_pos.mpr (inv_ne_zero hrem1)
    have hns_lt : Complex.normSq (rem z 1)⁻¹ < 25 := by
      rw [Complex.normSq_apply]; nlinarith [hinv1_re.1, hinv1_re.2, hinv1_im.1, hinv1_im.2]
    have hns_gt : (25 / 2 : ℝ) < Complex.normSq (rem z 1)⁻¹ := by
      rw [Complex.normSq_apply]; nlinarith [hinv1_re.1, hinv1_im.2]
    have hy_gt : (1 / 10 : ℝ) < (rem z 1).im := by
      rw [← inv_inv (rem z 1), Complex.inv_im, lt_div_iff₀ hns_pos]; nlinarith [hinv1_im.2, hns_lt]
    have hs_lt : (rem z 1).re ^ 2 + (rem z 1).im ^ 2 < 2 / 25 := by
      have hns_eq : (rem z 1).re ^ 2 + (rem z 1).im ^ 2 = (Complex.normSq (rem z 1)⁻¹)⁻¹ := by
        rw [Complex.normSq_inv, inv_inv, Complex.normSq_apply, pow_two, pow_two]
      rw [hns_eq, inv_lt_comm₀ hns_pos (by norm_num)]; linarith [hns_gt]
    nlinarith [hnorm_sq, hs_lt, hy_gt]

/-! ### Full prefixes, full sequences, and Dani–Nogueira concatenation -/

/-- A finite Hurwitz prefix `a : Fin n → GaussianInt` is **full** if `range n a = square`. -/
def IsFullPrefix (n : ℕ) (a : Fin n → GaussianInt) : Prop := range n a = square

theorem isFullPrefix_def (n : ℕ) (a : Fin n → GaussianInt) :
    IsFullPrefix n a ↔ range n a = square := Iff.rfl

@[simp, grind =] theorem isFullPrefix_iff (n : ℕ) (a : Fin n → GaussianInt) :
    IsFullPrefix n a ↔ range n a = square := Iff.rfl

/-- Every full prefix is regular. -/
theorem IsFullPrefix.isRegularPrefix {n : ℕ} {a : Fin n → GaussianInt} (ha : IsFullPrefix n a) :
    IsRegularPrefix n a := by
  rw [isRegularPrefix_iff_interior_range_nonempty, ha, interior_square]
  exact ⟨0, by simp [Complex.mem_reProdIm]; norm_num⟩

/-- The empty prefix is full. -/
theorem isFullPrefix_zero (a : Fin 0 → GaussianInt) : IsFullPrefix 0 a := by
  simp [isFullPrefix_def]

private lemma range_snoc_of_range_eq_square {n : ℕ} {a : Fin n → GaussianInt}
    (ha : range n a = square) (b : GaussianInt) :
    range (n + 1) (Fin.snoc a b) = range 1 ![b] := by
  rw [range_snoc, ha, range_one]; rfl

/-- Appending a digit `b` with `8 ≤ b.norm` to a full prefix yields a full prefix. -/
theorem isFullPrefix_snoc_of_isFullPrefix {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsFullPrefix n a) {b : GaussianInt} (hb : 8 ≤ b.norm) :
    IsFullPrefix (n + 1) (Fin.snoc a b) := by
  rw [isFullPrefix_def, range_snoc_of_range_eq_square ha, range_one_eq_square_of_eight_le_norm hb]

/-- Every prefix whose digits all satisfy `8 ≤ (a i).norm` is full. -/
theorem isFullPrefix_of_eight_le_norm {n : ℕ} {a : Fin n → GaussianInt}
    (h : ∀ i : Fin n, 8 ≤ (a i).norm) : IsFullPrefix n a := by
  induction n with
  | zero => exact isFullPrefix_zero a
  | succ n ih =>
    rw [← Fin.snoc_init_self a]
    exact isFullPrefix_snoc_of_isFullPrefix (ih fun i ↦ h i.castSucc) (h (Fin.last n))

/-- An infinite sequence `a : ℕ → GaussianInt` is **full** if every finite prefix is full. -/
def IsFullSeq (a : ℕ → GaussianInt) : Prop :=
  ∀ n : ℕ, IsFullPrefix n (fun i : Fin n ↦ a i.1)

theorem isFullSeq_def (a : ℕ → GaussianInt) :
    IsFullSeq a ↔ ∀ n : ℕ, IsFullPrefix n (fun i : Fin n ↦ a i.1) := Iff.rfl

/-- Every infinite sequence with `8 ≤ (a k).norm` for all `k` is full. -/
theorem isFullSeq_of_eight_le_norm {a : ℕ → GaussianInt} (h : ∀ k : ℕ, 8 ≤ (a k).norm) :
    IsFullSeq a :=
  fun _ ↦ isFullPrefix_of_eight_le_norm fun i ↦ h i.1

/-! #### Range-atom invariant and Dani–Nogueira concatenation (`Prop:PropConcat`) -/

private inductive AtomCmp : Type | ge | gt | eq

private def AtomCmp.holds (r : AtomCmp) (x : ℝ) : Prop :=
  match r with | .ge => 0 ≤ x | .gt => 0 < x | .eq => x = 0

private lemma atomCmp_div_pos_iff (r : AtomCmp) {x d : ℝ} (hd : 0 < d) :
    r.holds (x / d) ↔ r.holds x := by
  cases r
  · exact div_nonneg_iff.trans ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith),
      fun hx ↦ Or.inl ⟨hx, hd.le⟩⟩
  · exact div_pos_iff.trans ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith),
      fun hx ↦ Or.inl ⟨hx, hd⟩⟩
  · exact div_eq_zero_iff.trans ⟨fun h ↦ h.elim id (fun h2 ↦ by linarith), Or.inl⟩

private lemma atomCmp_sq_sub_iff (r : AtomCmp) {n : ℝ} (hn : 0 ≤ n) :
    r.holds (n - 1) ↔ r.holds (n ^ 2 - 1) := by
  have hn1 : 0 < n + 1 := by linarith
  rw [show n - 1 = (n ^ 2 - 1) / (n + 1) by field_simp [hn1.ne']; ring]
  exact atomCmp_div_pos_iff r hn1

private lemma atomCmp_pos_holds (r : AtomCmp) {x : ℝ} (hx : 0 < x) :
    r.holds x ↔ r ≠ .eq := by
  cases r <;> simp [AtomCmp.holds] <;> linarith

private inductive RangeAtom : Type
  | disk (r : AtomCmp) (c : GaussianInt)
  | reLine (r : AtomCmp)
  | imLine (r : AtomCmp)

private def RangeAtom.holds : RangeAtom → ℂ → Prop
  | .disk r c, w => r.holds (‖w - (c : ℂ)‖ - 1)
  | .reLine r, w => r.holds (w.re + 1 / 2)
  | .imLine r, w => r.holds (w.im + 1 / 2)

private def RangeAtom.ok : RangeAtom → Prop
  | .disk _ c => c.norm = 1 ∨ c.norm = 2
  | _ => True

private def HasRangeForm (S : Set ℂ) : Prop :=
  S = ∅ ∨ ∃ A : Set RangeAtom, (∀ p ∈ A, p.ok) ∧ S = {w ∈ square | ∀ p ∈ A, p.holds w}

private lemma norm_eq_sq_add_sq' (a : GaussianInt) : a.norm = a.re * a.re + a.im * a.im := by
  rw [GaussianInt.norm_eq_sq_add_sq]; ring

private lemma norm_eq_one_cases {e : GaussianInt} (he : e.norm = 1) :
    e = 1 ∨ e = -1 ∨ e = ⟨0, 1⟩ ∨ e = ⟨0, -1⟩ := by
  have hns : e.re * e.re + e.im * e.im = 1 := by rw [← norm_eq_sq_add_sq']; exact he
  have hr : -1 ≤ e.re ∧ e.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hi : -1 ≤ e.im ∧ e.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (by omega : e.re = -1 ∨ e.re = 0 ∨ e.re = 1) with h1 | h1 | h1 <;>
    rcases (by omega : e.im = -1 ∨ e.im = 0 ∨ e.im = 1) with h2 | h2 | h2
  · exfalso; rw [h1, h2] at hns; norm_num at hns
  · right; left; exact Zsqrtd.ext h1 h2
  · exfalso; rw [h1, h2] at hns; norm_num at hns
  · right; right; right; exact Zsqrtd.ext h1 h2
  · exfalso; rw [h1, h2] at hns; norm_num at hns
  · right; right; left; exact Zsqrtd.ext h1 h2
  · exfalso; rw [h1, h2] at hns; norm_num at hns
  · left; exact Zsqrtd.ext h1 h2
  · exfalso; rw [h1, h2] at hns; norm_num at hns

private lemma unit_mul_re_bounds {e : GaussianInt} (he : e.norm = 1) {w : ℂ} (hw : w ∈ square) :
    -1 / 2 ≤ ((e : ℂ) * w).re ∧ ((e : ℂ) * w).re ≤ 1 / 2 := by
  have hsq := mem_square_iff.mp hw
  rcases norm_eq_one_cases he with rfl | rfl | rfl | rfl
  · simp only [GaussianInt.toComplex_one, one_mul]; exact ⟨hsq.1.1, hsq.1.2.le⟩
  · simp only [GaussianInt.toComplex_neg, GaussianInt.toComplex_one, neg_one_mul, Complex.neg_re]
    exact ⟨by linarith [hsq.1.2], by linarith [hsq.1.1]⟩
  · rw [show ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I from by
      apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex],
      Complex.I_mul_re]
    exact ⟨by linarith [hsq.2.2], by linarith [hsq.2.1]⟩
  · rw [show ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I from by
      apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex],
      neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    exact ⟨hsq.2.1, hsq.2.2.le⟩

private lemma unit_mul_add_linfMin {e c : GaussianInt} (he : e.norm = 1) (hc : 3 ≤ c.linfMin)
    {w : ℂ} (hw : w ∈ square) :
    |(e * c).re| ≥ 3 ∧
      ((e * c).re ≤ -3 → ((e : ℂ) * (w + (c : ℂ))).re < 1 / 2) ∧
      (3 ≤ (e * c).re → 1 / 2 < ((e : ℂ) * (w + (c : ℂ))).re) := by
  have hcre : 3 ≤ |c.re| := hc.trans (GaussianInt.linfMin_le_abs_re c)
  have hcim : 3 ≤ |c.im| := hc.trans (GaussianInt.linfMin_le_abs_im c)
  have hw_bds := unit_mul_re_bounds he hw
  have hmul : ((e : ℂ) * (w + (c : ℂ))).re =
      ((e : ℂ) * w).re + ((e * c).re : ℝ) := by
    rw [mul_add, Complex.add_re, ← GaussianInt.toComplex_mul, GaussianInt.re_toComplex]
  have habs : 3 ≤ |(e * c).re| := by
    rcases norm_eq_one_cases he with rfl | rfl | rfl | rfl
    · simpa using hcre
    · simp [hcre]
    · have hre : (⟨0, 1⟩ * c).re = -c.im := by
        have h := congrArg Complex.re (GaussianInt.toComplex_mul ⟨0, 1⟩ c)
        rw [GaussianInt.re_toComplex, Complex.mul_re, GaussianInt.re_toComplex,
          GaussianInt.im_toComplex, GaussianInt.re_toComplex, GaussianInt.im_toComplex] at h
        simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_sub] at h
        exact Int.cast_injective (α := ℝ) (by push_cast; exact h)
      rw [hre, abs_neg]; exact hcim
    · have hre : (⟨0, -1⟩ * c).re = c.im := by
        have h := congrArg Complex.re (GaussianInt.toComplex_mul ⟨0, -1⟩ c)
        rw [GaussianInt.re_toComplex, Complex.mul_re, GaussianInt.re_toComplex,
          GaussianInt.im_toComplex, GaussianInt.re_toComplex, GaussianInt.im_toComplex] at h
        simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, neg_mul, one_mul,
          zero_sub, neg_neg] at h
        exact Int.cast_injective (α := ℝ) h
      rw [hre]; exact hcim
  refine ⟨habs, fun hle ↦ ?_, fun hge ↦ ?_⟩ <;> rw [hmul]
  · have hle' : ((e * c).re : ℝ) ≤ -3 := by exact_mod_cast hle
    linarith [hw_bds.2]
  · have hge' : (3 : ℝ) ≤ (e * c).re := by exact_mod_cast hge
    linarith [hw_bds.1]

private lemma normSq_add_ge_of_three_le_linfMin {c : GaussianInt} (hc : 3 ≤ c.linfMin)
    {w : ℂ} (hw : w ∈ square) : (25 / 2 : ℝ) ≤ Complex.normSq (w + (c : ℂ)) := by
  have hsq := mem_square_iff.mp hw
  have hcre : 3 ≤ |c.re| := hc.trans (GaussianInt.linfMin_le_abs_re c)
  have hcim : 3 ≤ |c.im| := hc.trans (GaussianInt.linfMin_le_abs_im c)
  have hcoord : ∀ {x : ℝ} {k : ℤ}, -1 / 2 ≤ x → x ≤ 1 / 2 → 3 ≤ |k| → 5 / 2 ≤ |x + k| := by
    intro x k hx1 hx2 hk
    rcases le_or_gt 0 k with h0 | h0
    · have hk3 : (3 : ℝ) ≤ k := by
        exact_mod_cast (by rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega : 3 ≤ k)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk3 : (k : ℝ) ≤ -3 := by
        exact_mod_cast (by rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega : k ≤ -3)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hre : 5 / 2 ≤ |(w + (c : ℂ)).re| := by
    rw [Complex.add_re, GaussianInt.re_toComplex]; exact hcoord hsq.1.1 hsq.1.2.le hcre
  have him : 5 / 2 ≤ |(w + (c : ℂ)).im| := by
    rw [Complex.add_im, GaussianInt.im_toComplex]; exact hcoord hsq.2.1 hsq.2.2.le hcim
  rw [Complex.normSq_apply, ← pow_two, ← pow_two, ← sq_abs (w + (c : ℂ)).re,
    ← sq_abs (w + (c : ℂ)).im]
  nlinarith

private lemma inv_add_mem_interior_square_of_three_le_linfMin {c : GaussianInt}
    (hc : 3 ≤ c.linfMin) {w : ℂ} (hw : w ∈ square) :
    (w + (c : ℂ))⁻¹ ∈ interior square := by
  have hn_sq : (25 / 2 : ℝ) ≤ ‖w + (c : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; exact normSq_add_ge_of_three_le_linfMin hc hw
  have hgt2 : (2 : ℝ) < ‖w + (c : ℂ)‖ := by nlinarith [norm_nonneg (w + (c : ℂ))]
  have hne : w + (c : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnorm_lt : ‖(w + (c : ℂ))⁻¹‖ < 1 / 2 := by
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]; norm_num; exact hgt2
  rw [interior_square, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
  have h1 := abs_lt.mp ((abs_re_le_norm (w + (c : ℂ))⁻¹).trans_lt hnorm_lt)
  have h2 := abs_lt.mp ((abs_im_le_norm (w + (c : ℂ))⁻¹).trans_lt hnorm_lt)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma one_lt_norm_inv_add_sub_diag_of_three_le_linfMin {c d : GaussianInt}
    (hc : 3 ≤ c.linfMin) (hd : d.norm = 2) {w : ℂ} (hw : w ∈ square) :
    1 < ‖(w + (c : ℂ))⁻¹ - (d : ℂ)‖ := by
  have hn_sq : (25 / 2 : ℝ) ≤ ‖w + (c : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; exact normSq_add_ge_of_three_le_linfMin hc hw
  have h3 : (3 : ℝ) ≤ ‖w + (c : ℂ)‖ := by nlinarith [norm_nonneg (w + (c : ℂ))]
  have hne : w + (c : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv_lt : ‖(w + (c : ℂ))⁻¹‖ ≤ 1 / 3 := by
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]; norm_num; exact h3
  have hd_norm : ‖(d : ℂ)‖ = Real.sqrt 2 := by rw [norm_toComplex_eq_sqrt_norm, hd]; norm_num
  have htri := norm_sub_norm_le (d : ℂ) (w + (c : ℂ))⁻¹
  rw [norm_sub_rev] at htri
  have hs2 : 4 / 3 < Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma holds_unit_iff {e : GaussianInt} (he : e.norm = 1) (r : AtomCmp)
    {u : ℂ} (hu : u ≠ 0) :
    r.holds (‖u - (e : ℂ)‖ - 1) ↔ r.holds (1 / 2 - ((e : ℂ) * u⁻¹).re) := by
  have he_sq : Complex.normSq (e : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_toComplex_sq_eq_norm, he]; norm_num
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  have hconj : ((e : ℂ) * starRingEnd ℂ u).re = (u * starRingEnd ℂ (e : ℂ)).re := by
    have h := Complex.conj_re (u * starRingEnd ℂ (e : ℂ))
    rw [map_mul, Complex.conj_conj, mul_comm] at h; exact h
  have hmul : ((e : ℂ) * u⁻¹).re = (Complex.normSq u)⁻¹ * (u * starRingEnd ℂ (e : ℂ)).re := by
    have h1 : (e : ℂ) * u⁻¹ = (((Complex.normSq u)⁻¹ : ℝ) : ℂ) * ((e : ℂ) * starRingEnd ℂ u) := by
      rw [Complex.inv_def]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, hconj]
  have hid : 1 / 2 - ((e : ℂ) * u⁻¹).re = (‖u - (e : ℂ)‖ ^ 2 - 1) / (2 * Complex.normSq u) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, he_sq, hmul]
    field_simp [hns.ne']; ring
  rw [atomCmp_sq_sub_iff r (norm_nonneg _), hid, atomCmp_div_pos_iff r (by linarith)]

private lemma holds_diag_inv_iff {d : GaussianInt} (hd : d.norm = 2) (r : AtomCmp)
    {z : ℂ} (hz : z ≠ 0) :
    r.holds (‖z⁻¹ - (d : ℂ)‖ - 1) ↔ r.holds (‖z - (star d : ℂ)‖ - 1) := by
  have hd_sq : Complex.normSq (d : ℂ) = 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_toComplex_sq_eq_norm, hd]; norm_num
  have hsd_sq : Complex.normSq (starRingEnd ℂ (d : ℂ)) = 2 := by
    rw [Complex.normSq_conj, hd_sq]
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hconj : (starRingEnd ℂ z * starRingEnd ℂ (d : ℂ)).re =
      (z * starRingEnd ℂ (starRingEnd ℂ (d : ℂ))).re := by
    have h := Complex.conj_re (z * starRingEnd ℂ (starRingEnd ℂ (d : ℂ)))
    rw [map_mul, Complex.conj_conj] at h; exact h
  have hmul : (z⁻¹ * starRingEnd ℂ (d : ℂ)).re =
      (Complex.normSq z)⁻¹ * (z * starRingEnd ℂ (starRingEnd ℂ (d : ℂ))).re := by
    have h1 : z⁻¹ * starRingEnd ℂ (d : ℂ) =
        (((Complex.normSq z)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ z * starRingEnd ℂ (d : ℂ)) := by
      rw [Complex.inv_def]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, hconj]
  have hid : ‖z⁻¹ - (d : ℂ)‖ ^ 2 - 1 = (‖z - (star d : ℂ)‖ ^ 2 - 1) / Complex.normSq z := by
    change ‖z⁻¹ - (d : ℂ)‖ ^ 2 - 1 = (‖z - starRingEnd ℂ (d : ℂ)‖ ^ 2 - 1) / Complex.normSq z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hd_sq,
      Complex.normSq_sub, hsd_sq, Complex.normSq_inv, hmul]
    field_simp [hns.ne']; ring
  rw [atomCmp_sq_sub_iff r (norm_nonneg _), atomCmp_sq_sub_iff r (norm_nonneg _), hid,
    atomCmp_div_pos_iff r hns]

private lemma hasRangeForm_inter {S₁ S₂ : Set ℂ} (h₁ : HasRangeForm S₁) (h₂ : HasRangeForm S₂) :
    HasRangeForm (S₁ ∩ S₂) := by
  rcases h₁ with rfl | ⟨A₁, hA₁, rfl⟩
  · exact Or.inl (Set.empty_inter S₂)
  rcases h₂ with rfl | ⟨A₂, hA₂, rfl⟩
  · exact Or.inl (Set.inter_empty _)
  refine Or.inr ⟨A₁ ∪ A₂, fun p hp ↦ hp.elim (hA₁ p) (hA₂ p), ?_⟩
  ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨⟨hw, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hw, fun p hp ↦ hp.elim (h1 p) (h2 p)⟩,
    fun ⟨hw, h⟩ ↦ ⟨⟨hw, fun p hp ↦ h p (Or.inl hp)⟩, ⟨hw, fun p hp ↦ h p (Or.inr hp)⟩⟩⟩

private lemma hasRangeForm_disk_any (r : AtomCmp) (c : GaussianInt) :
    HasRangeForm {w ∈ square | (RangeAtom.disk r c).holds w} := by
  by_cases hc4 : 4 ≤ c.norm
  · have hlt : ∀ {w : ℂ}, w ∈ square → 0 < ‖w - (c : ℂ)‖ - 1 := fun {w} hw ↦ by
      have hcn : (2 : ℝ) ≤ ‖(c : ℂ)‖ := by
        have : (4 : ℝ) ≤ ‖(c : ℂ)‖ ^ 2 := by rw [norm_toComplex_sq_eq_norm]; exact_mod_cast hc4
        nlinarith [norm_nonneg (c : ℂ)]
      have htri := norm_sub_norm_le (c : ℂ) w
      rw [norm_sub_rev] at htri; linarith [norm_lt_one_of_mem_square hw]
    by_cases hreq : r = .eq
    · subst hreq; left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, RangeAtom.holds, AtomCmp.holds]
      intro hw; linarith [hlt hw]
    · refine Or.inr ⟨∅, fun p hp ↦ hp.elim, ?_⟩
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_implies, RangeAtom.holds]
      exact ⟨fun hw ↦ ⟨hw.1, by simp⟩,
        fun hw ↦ ⟨hw.1, (atomCmp_pos_holds r (hlt hw.1)).mpr hreq⟩⟩
  · by_cases hc0 : c.norm = 0
    · left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw h
      have hsq : c.re * c.re + c.im * c.im = 0 := by rw [← norm_eq_sq_add_sq']; exact hc0
      have hre : c.re = 0 := by nlinarith
      have him : c.im = 0 := by nlinarith
      have hc_zero : c = 0 := Zsqrtd.ext hre him
      have hw_lt := norm_lt_one_of_mem_square hw
      simp only [RangeAtom.holds, hc_zero, GaussianInt.toComplex_zero, sub_zero] at h
      cases r <;> change _ at h <;> dsimp only [AtomCmp.holds] at h <;> linarith
    · have hne3 : c.norm ≠ 3 := by
        intro h3
        have hsq : c.re * c.re + c.im * c.im = 3 := by rw [← norm_eq_sq_add_sq']; exact h3
        have hr : -1 ≤ c.re ∧ c.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        have hi : -1 ≤ c.im ∧ c.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
        rcases (by omega : c.re = -1 ∨ c.re = 0 ∨ c.re = 1) with h1 | h1 | h1 <;>
          rcases (by omega : c.im = -1 ∨ c.im = 0 ∨ c.im = 1) with h2 | h2 | h2 <;>
          exact absurd hsq (by rw [h1, h2]; norm_num)
      have hc12 : c.norm = 1 ∨ c.norm = 2 := by
        have h0 : 0 ≤ c.norm := by rw [GaussianInt.norm_eq_sq_add_sq]; positivity
        omega
      exact Or.inr ⟨{RangeAtom.disk r c}, fun p hp ↦ by rcases hp with rfl; exact hc12,
        by ext w; simp⟩

private lemma add_toComplex_ne_zero {b : GaussianInt} (hb : 2 ≤ b.norm) {w : ℂ}
    (hw : w ∈ square) : w + (b : ℂ) ≠ 0 := fun h0 ↦ by
  have hbn : (2 : ℝ) ≤ ‖(b : ℂ)‖ ^ 2 := by rw [norm_toComplex_sq_eq_norm]; exact_mod_cast hb
  have hwsq : ‖w‖ ^ 2 ≤ 1 / 2 := norm_sq_le_half_of_mem_square hw
  have : w = -(b : ℂ) := eq_neg_of_add_eq_zero_left h0
  rw [this, norm_neg] at hwsq; linarith

private lemma hasRangeForm_unit_inv (e b : GaussianInt) (he : e.norm = 1) (r : AtomCmp)
    (hb : 2 ≤ b.norm) :
    HasRangeForm {w ∈ square | (RangeAtom.disk r e).holds (w + (b : ℂ))⁻¹} := by
  have htriv : HasRangeForm square := Or.inr ⟨∅, fun p hp ↦ hp.elim, by ext w; simp⟩
  have heq_iff : ∀ {w : ℂ}, w ∈ square →
      (r.holds (‖(w + (b : ℂ))⁻¹ - (e : ℂ)‖ - 1) ↔
        r.holds (1 / 2 - ((e : ℂ) * w).re - ((e * b).re : ℝ))) := fun {w} hw ↦ by
    have hi := holds_unit_iff he r (inv_ne_zero (add_toComplex_ne_zero hb hw))
    rw [inv_inv, mul_add, Complex.add_re, ← GaussianInt.toComplex_mul,
      GaussianInt.re_toComplex] at hi
    simpa [sub_sub] using hi
  have hconst_pos : ∀ (hpos : ∀ {w : ℂ}, w ∈ square →
      0 < 1 / 2 - ((e : ℂ) * w).re - ((e * b).re : ℝ)),
      HasRangeForm {w ∈ square | (RangeAtom.disk r e).holds (w + (b : ℂ))⁻¹} := fun hpos ↦ by
    by_cases hreq : r = .eq
    · subst hreq; left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hw hh; dsimp only [RangeAtom.holds] at hh; rw [heq_iff hw] at hh
      change _ = 0 at hh; linarith [hpos hw]
    · convert htriv using 1; ext w
      exact ⟨fun h ↦ h.1,
        fun hw ↦ ⟨hw, (heq_iff hw).mpr ((atomCmp_pos_holds r (hpos hw)).mpr hreq)⟩⟩
  have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by
    apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  have hmI : ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I := by
    apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  by_cases hneg : (e * b).re ≤ -1
  · exact hconst_pos fun hw ↦ by
      have : ((e * b).re : ℝ) ≤ -1 := by exact_mod_cast hneg
      linarith [(unit_mul_re_bounds he hw).2]
  by_cases hge2 : 2 ≤ (e * b).re
  · left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw hh; dsimp only [RangeAtom.holds] at hh; rw [heq_iff hw] at hh
    have : (2 : ℝ) ≤ (e * b).re := by exact_mod_cast hge2
    cases r <;> dsimp only [AtomCmp.holds] at hh <;> linarith [(unit_mul_re_bounds he hw).1]
  have heb_cases : (e * b).re = 0 ∨ (e * b).re = 1 := by omega
  rcases heb_cases with h0 | h1
  · rcases norm_eq_one_cases he with rfl | rfl | rfl | rfl
    · exact hconst_pos fun hw ↦ by
        rw [h0, Int.cast_zero, sub_zero, GaussianInt.toComplex_one, one_mul]
        linarith [(mem_square_iff.mp hw).1.2]
    · refine Or.inr ⟨{.reLine r}, fun p hp ↦ by rcases hp with rfl; trivial, ?_⟩
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, RangeAtom.holds]
      refine and_congr_right fun hw ↦ ?_
      rw [heq_iff hw, h0, Int.cast_zero, sub_zero, GaussianInt.toComplex_neg,
        GaussianInt.toComplex_one, neg_one_mul, Complex.neg_re, sub_neg_eq_add, add_comm]
    · refine Or.inr ⟨{.imLine r}, fun p hp ↦ by rcases hp with rfl; trivial, ?_⟩
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, RangeAtom.holds]
      refine and_congr_right fun hw ↦ ?_
      rw [heq_iff hw, h0, Int.cast_zero, sub_zero, hI, Complex.I_mul_re, sub_neg_eq_add, add_comm]
    · exact hconst_pos fun hw ↦ by
        rw [h0, Int.cast_zero, sub_zero, hmI, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
        linarith [(mem_square_iff.mp hw).2.2]
  · have hnonpos : ∀ {w : ℂ}, w ∈ square →
        1 / 2 - ((e : ℂ) * w).re - ((e * b).re : ℝ) ≤ 0 := fun hw ↦ by
      rw [h1, Int.cast_one]; linarith [(unit_mul_re_bounds he hw).1]
    have hcase_eq : HasRangeForm
        {w ∈ square | 1 / 2 - ((e : ℂ) * w).re - ((e * b).re : ℝ) = 0} := by
      rcases norm_eq_one_cases he with rfl | rfl | rfl | rfl
      · refine Or.inr ⟨{.reLine .eq}, fun p hp ↦ by rcases hp with rfl; trivial, ?_⟩
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, RangeAtom.holds,
          AtomCmp.holds]
        exact and_congr_right fun hw ↦ by
          rw [h1, Int.cast_one, GaussianInt.toComplex_one, one_mul]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw hh; rw [h1, Int.cast_one, GaussianInt.toComplex_neg, GaussianInt.toComplex_one,
          neg_one_mul, Complex.neg_re] at hh
        linarith [(mem_square_iff.mp hw).1.2]
      · left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw hh; rw [h1, Int.cast_one, hI, Complex.I_mul_re] at hh
        linarith [(mem_square_iff.mp hw).2.2]
      · refine Or.inr ⟨{.imLine .eq}, fun p hp ↦ by rcases hp with rfl; trivial, ?_⟩
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, RangeAtom.holds,
          AtomCmp.holds]
        exact and_congr_right fun hw ↦ by
          rw [h1, Int.cast_one, hmI, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    cases r
    · convert hcase_eq using 1; ext w
      exact and_congr_right fun hw ↦ by
        dsimp only [RangeAtom.holds]; rw [heq_iff hw]; change 0 ≤ _ ↔ _ = 0
        exact ⟨fun h ↦ le_antisymm (hnonpos hw) h, fun h ↦ h.ge⟩
    · left; ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hh; dsimp only [RangeAtom.holds] at hh; rw [heq_iff hw] at hh
      change 0 < _ at hh; linarith [hnonpos hw]
    · convert hcase_eq using 1; ext w; exact and_congr_right fun hw ↦ heq_iff hw

private lemma hasRangeForm_step_atom (p : RangeAtom) (hp : p.ok) (b : GaussianInt)
    (hb : 2 ≤ b.norm) :
    HasRangeForm {w ∈ square | p.holds (w + (b : ℂ))⁻¹} := by
  cases p with
  | disk r c =>
    rcases hp with hc1 | hc2
    · exact hasRangeForm_unit_inv c b hc1 r hb
    · convert hasRangeForm_disk_any r (star c - b) using 1
      ext w; refine and_congr_right fun hw ↦ ?_; dsimp only [RangeAtom.holds]
      rw [holds_diag_inv_iff hc2 r (add_toComplex_ne_zero hb hw), GaussianInt.toComplex_sub,
        GaussianInt.toComplex_star]
      have heq : w + (b : ℂ) - star (c : ℂ) = w - (starRingEnd ℂ (c : ℂ) - (b : ℂ)) := by
        change w + (b : ℂ) - starRingEnd ℂ (c : ℂ) = _; ring
      rw [heq]
  | reLine r =>
    convert hasRangeForm_disk_any r (-1 - b) using 1
    ext w; refine and_congr_right fun hw ↦ ?_
    have hu := holds_unit_iff (e := -1) (by simp [Zsqrtd.norm_def]) r (add_toComplex_ne_zero hb hw)
    have hrhs : (w + (b : ℂ))⁻¹.re + 1 / 2 =
        1 / 2 - (((-1 : GaussianInt) : ℂ) * (w + (b : ℂ))⁻¹).re := by
      rw [GaussianInt.toComplex_neg, GaussianInt.toComplex_one, neg_one_mul, Complex.neg_re]; ring
    dsimp only [RangeAtom.holds]
    rw [hrhs, ← hu, GaussianInt.toComplex_sub, GaussianInt.toComplex_neg, GaussianInt.toComplex_one]
    have heq : w + (b : ℂ) - (-1 : ℂ) = w - (-1 - (b : ℂ)) := by ring
    rw [heq]
  | imLine r =>
    convert hasRangeForm_disk_any r (⟨0, 1⟩ - b) using 1
    ext w; refine and_congr_right fun hw ↦ ?_
    have hu := holds_unit_iff (e := ⟨0, 1⟩) (by simp [Zsqrtd.norm_def]) r
      (add_toComplex_ne_zero hb hw)
    have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by
      apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]
    have hrhs : (w + (b : ℂ))⁻¹.im + 1 / 2 =
        1 / 2 - (((⟨0, 1⟩ : GaussianInt) : ℂ) * (w + (b : ℂ))⁻¹).re := by
      rw [hI, Complex.I_mul_re]; ring
    dsimp only [RangeAtom.holds]
    rw [hrhs, ← hu, GaussianInt.toComplex_sub, hI]
    have heq : w + (b : ℂ) - Complex.I = w - (Complex.I - (b : ℂ)) := by ring
    rw [heq]

private lemma hasRangeForm_rangeStep {S : Set ℂ} (hS : HasRangeForm S) (b : GaussianInt) :
    HasRangeForm (rangeStep b S) := by
  rcases hS with rfl | ⟨A, hA, rfl⟩
  · exact Or.inl (rangeStep_empty b)
  by_cases hb : b.norm < 2
  · exact Or.inl (rangeStep_eq_empty_of_norm_lt_two (fun _ h ↦ h.1) hb)
  have hb2 : 2 ≤ b.norm := by omega
  have hbase : HasRangeForm (range 1 ![b]) := by
    rw [show range 1 ![b] =
        ({w ∈ square | (RangeAtom.disk .ge (⟨-1, 0⟩ - b)).holds w} ∩
          {w ∈ square | (RangeAtom.disk .ge (⟨0, 1⟩ - b)).holds w}) ∩
        ({w ∈ square | (RangeAtom.disk .gt (⟨1, 0⟩ - b)).holds w} ∩
          {w ∈ square | (RangeAtom.disk .gt (⟨0, -1⟩ - b)).holds w}) by
      rw [range_one_eq_inter]; ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_closedExterior_iff, mem_openExterior_iff,
        Set.mem_ofPred_eq, RangeAtom.holds, AtomCmp.holds, sub_nonneg, sub_pos,
        GaussianInt.toComplex_sub, GaussianInt.toComplex_def', Int.cast_neg, Int.cast_one,
        Int.cast_zero, zero_mul, add_zero, one_mul, zero_add, neg_mul]
      have hrew : ∀ p : ℂ, w - (p - (b : ℂ)) = w + (b : ℂ) - p := fun _ ↦ by ring
      rw [hrew (-1), hrew Complex.I, hrew 1, hrew (-Complex.I)]
      tauto]
    exact hasRangeForm_inter (hasRangeForm_inter
      (hasRangeForm_disk_any .ge _) (hasRangeForm_disk_any .ge _))
      (hasRangeForm_inter (hasRangeForm_disk_any .gt _) (hasRangeForm_disk_any .gt _))
  have hiInter : ∀ {ι : Type} (F : ι → Set ℂ), (∀ i, HasRangeForm (F i)) →
      HasRangeForm (square ∩ ⋂ i, F i) := fun F hF ↦ by
    by_cases hem : ∃ i, F i = ∅
    · obtain ⟨i, hi⟩ := hem
      left; ext w; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false,
        iff_false, not_and]; intro _ h; have := h i; rw [hi] at this; exact this
    · push Not at hem
      have hne : ∀ i, F i ≠ ∅ := fun i h ↦ (hem i).ne_empty h
      choose A hA hFA using fun i ↦ (hF i).resolve_left (hne i)
      refine Or.inr ⟨⋃ i, A i, fun p hp ↦ ?_, ?_⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp; exact hA i p hi
      · ext w; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, fun p ⟨i, hi⟩ ↦ by
            have hi' := h i; rw [hFA i] at hi'; exact hi'.2 p hi⟩,
          fun ⟨hw, h⟩ ↦ ⟨hw, fun i ↦ by rw [hFA i]; exact ⟨hw, fun p hp ↦ h p ⟨i, hp⟩⟩⟩⟩
  have hrest : HasRangeForm (square ∩ ⋂ p : A, {w ∈ square | p.1.holds (w + (b : ℂ))⁻¹}) :=
    hiInter _ fun p ↦ hasRangeForm_step_atom p.1 (hA p.1 p.2) b hb2
  convert hasRangeForm_inter hbase hrest using 1
  ext w; simp only [mem_rangeStep_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_ofPred_eq, range_one, Subtype.forall]
  exact ⟨fun ⟨hw, ⟨hsq, hA_holds⟩, hinv0⟩ ↦ ⟨⟨hw, hsq, hinv0⟩, hw, fun p hp ↦ ⟨hw, hA_holds p hp⟩⟩,
    fun ⟨⟨hw, hsq, hinv0⟩, _, hA_holds⟩ ↦ ⟨hw, ⟨hsq, fun p hp ↦ (hA_holds p hp).2⟩, hinv0⟩⟩

private lemma hasRangeForm_range (n : ℕ) (a : Fin n → GaussianInt) : HasRangeForm (range n a) := by
  induction n with
  | zero => rw [range_zero]; exact Or.inr ⟨∅, fun p hp ↦ hp.elim, by ext w; simp⟩
  | succ n ih => rw [← Fin.snoc_init_self a, range_snoc]; exact hasRangeForm_rangeStep (ih _) _

/-- **Dani–Nogueira full-prefix criterion (`Prop:PropConcat` part 1)**: if a nonempty cylinder
prefix `a` of length `n + 1` ends in a digit `c` with `3 ≤ c.linfMin`, then `a` is a full
prefix (`range (n + 1) a = square`), hence regular. -/
theorem isFullPrefix_of_three_le_linfMin_last {n : ℕ} {a : Fin (n + 1) → GaussianInt}
    (hne : (cylinder (n + 1) a).Nonempty) (hc : 3 ≤ (a (Fin.last n)).linfMin) :
    IsFullPrefix (n + 1) a := by
  rw [isFullPrefix_def, ← Fin.snoc_init_self a, range_snoc]
  set c := a (Fin.last n)
  obtain ⟨w₀, hw₀⟩ := cylinder_nonempty_iff_range_nonempty.mp hne
  rw [← Fin.snoc_init_self a, range_snoc] at hw₀
  rcases hasRangeForm_range n (Fin.init a) with h0 | ⟨A, hA, hrange⟩
  · exfalso; simp [h0] at hw₀
  rw [hrange] at hw₀ ⊢
  refine subset_antisymm (rangeStep_subset_square _ _) fun w hw ↦ ?_
  have hc2 : 2 ≤ c.norm := by have := GaussianInt.two_mul_linfMin_sq_le_norm c; nlinarith
  have hw_int := inv_add_mem_interior_square_of_three_le_linfMin hc hw
  have hw₀_int := inv_add_mem_interior_square_of_three_le_linfMin hc hw₀.1
  refine ⟨hw, ⟨⟨interior_subset hw_int, fun p hp ↦ ?_⟩, inv_ne_zero (add_toComplex_ne_zero hc2 hw)⟩⟩
  have hp₀ := hw₀.2.1.2 p hp
  have hw₀_ne : w₀ + (c : ℂ) ≠ 0 := fun h0 ↦ hw₀.2.2 (by rw [h0, inv_zero]; exact rfl)
  cases p with
  | disk r d =>
    rcases hA _ hp with hd1 | hd2
    · obtain ⟨_, hle, hge⟩ := unit_mul_add_linfMin hd1 hc hw₀.1
      obtain ⟨_, hle', _⟩ := unit_mul_add_linfMin hd1 hc hw
      have hu₀ := (holds_unit_iff hd1 r (inv_ne_zero hw₀_ne)).mp hp₀
      have hu := (holds_unit_iff hd1 r (inv_ne_zero (add_toComplex_ne_zero hc2 hw))).mpr
      rw [inv_inv] at hu₀ hu; apply hu
      rcases le_or_gt 0 ((d * c).re) with h0 | h0
      · have hgt := hge (by rcases abs_cases (d * c).re with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
        exfalso; cases r <;> dsimp only [AtomCmp.holds] at hu₀ <;> linarith
      · have hd3 : (d * c).re ≤ -3 := by rcases abs_cases (d * c).re with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have hlt := hle' hd3
        cases r
        · exact (sub_pos.mpr hlt).le
        · exact sub_pos.mpr hlt
        · exfalso; have hlt₀ := hle hd3; dsimp only [AtomCmp.holds] at hu₀; linarith
    · have hgt := one_lt_norm_inv_add_sub_diag_of_three_le_linfMin hc hd2 hw
      have hgt₀ := one_lt_norm_inv_add_sub_diag_of_three_le_linfMin hc hd2 hw₀.1
      cases r
      · exact (sub_pos.mpr hgt).le
      · exact sub_pos.mpr hgt
      · exfalso; dsimp only [RangeAtom.holds, AtomCmp.holds] at hp₀; linarith
  | reLine r =>
    have hre := (interior_square ▸ hw_int : (w + (c : ℂ))⁻¹ ∈ _)
    have hre₀ := (interior_square ▸ hw₀_int : (w₀ + (c : ℂ))⁻¹ ∈ _)
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hre hre₀
    cases r
    · exact (sub_lt_iff_lt_add'.mp (by linarith [hre.1.1])).le
    · change 0 < (w + (c : ℂ))⁻¹.re + 1 / 2; linarith [hre.1.1]
    · exfalso; change (w₀ + (c : ℂ))⁻¹.re + 1 / 2 = 0 at hp₀; linarith [hre₀.1.1]
  | imLine r =>
    have him := (interior_square ▸ hw_int : (w + (c : ℂ))⁻¹ ∈ _)
    have him₀ := (interior_square ▸ hw₀_int : (w₀ + (c : ℂ))⁻¹ ∈ _)
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at him him₀
    cases r
    · exact (sub_lt_iff_lt_add'.mp (by linarith [him.2.1])).le
    · change 0 < (w + (c : ℂ))⁻¹.im + 1 / 2; linarith [him.2.1]
    · exfalso; change (w₀ + (c : ℂ))⁻¹.im + 1 / 2 = 0 at hp₀; linarith [him₀.2.1]

/-- **Dani–Nogueira concatenation (`Prop:PropConcat` part 2)**: if `a` (`1 ≤ n`) is regular and
its last digit `a ⟨n - 1, _⟩` satisfies `3 ≤ linfMin`, then concatenating `a` with ANY regular
prefix `b` of length `m` produces a regular prefix `Fin.append a b` of length `n + m`, with
`range (n + m) (Fin.append a b) = range m b`. -/
theorem range_append_of_three_le_linfMin {n m : ℕ} (hn : 1 ≤ n)
    {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a)
    (hc : 3 ≤ (a ⟨n - 1, by omega⟩).linfMin) (b : Fin m → GaussianInt) :
    range (n + m) (Fin.append a b) = range m b := by
  have ha_full : range n a = square := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact isFullPrefix_of_three_le_linfMin_last (ha.mono interior_subset) hc
  induction m with
  | zero =>
    have heq : Fin.append a b = (fun i : Fin n ↦ a i) := by
      funext i; exact Fin.append_left a b i
    change range n (Fin.append a b) = range 0 b
    rw [heq, range_zero]; exact ha_full
  | succ m ih =>
    have hnat : n + (m + 1) = n + m + 1 := (Nat.add_assoc n m 1).symm
    let g : Fin (n + m + 1) → GaussianInt :=
      Fin.snoc (Fin.append a (Fin.init b)) (b (Fin.last m))
    have hsnoc : Fin.append a b = g ∘ Fin.cast hnat := by
      funext i; simp only [Function.comp_apply, Fin.cast]
      by_cases hi : i.1 < n + m
      · rw [show g ⟨i.1, _⟩ = Fin.append a (Fin.init b) ⟨i.1, hi⟩ from
          Fin.snoc_castSucc _ _ ⟨i.1, hi⟩]
        by_cases hin : i.1 < n
        · rw [fin_append_lt a b i.1 hin, fin_append_lt a (Fin.init b) i.1 hin]
        · rw [fin_append_ge a b i.1 i.2 hin, fin_append_ge a (Fin.init b) i.1 hi hin]; rfl
      · have hil : i.1 = n + m := by omega
        have hlast : (⟨i.1, by rw [← hnat]; exact i.2⟩ : Fin (n + m + 1)) = Fin.last (n + m) := by
          ext; exact hil
        have hglast : g (Fin.last (n + m)) = b (Fin.last m) := by
          dsimp [g]; exact Fin.snoc_last _ _
        rw [show g ⟨i.1, by rw [← hnat]; exact i.2⟩ = b (Fin.last m) from
          (congrArg g hlast).trans hglast, fin_append_ge a b i.1 i.2 (by omega)]
        congr 1; ext; simp [hil]
    have hrange_cast : range (n + (m + 1)) (Fin.append a b) = range (n + m + 1) g := by
      rw [hsnoc]; cases hnat; rfl
    rw [hrange_cast, range_snoc, ih (Fin.init b),
      show range (m + 1) b = range (m + 1) (Fin.snoc (Fin.init b) (b (Fin.last m))) by
        rw [Fin.snoc_init_self], range_snoc]

/-- Regularity is preserved under concatenation after a digit with `3 ≤ linfMin`. -/
theorem isRegularPrefix_append_of_three_le_linfMin {n m : ℕ} (hn : 1 ≤ n)
    {a : Fin n → GaussianInt} (ha : IsRegularPrefix n a)
    (hc : 3 ≤ (a ⟨n - 1, by omega⟩).linfMin) {b : Fin m → GaussianInt}
    (hb : IsRegularPrefix m b) : IsRegularPrefix (n + m) (Fin.append a b) := by
  rw [isRegularPrefix_iff_interior_range_nonempty, range_append_of_three_le_linfMin hn ha hc b]
  exact isRegularPrefix_iff_interior_range_nonempty.mp hb

/-- **Full-range one-step extension (`Prop:PropConcat` part 3)**: every regular prefix `a` can be
extended by a digit `b` with `3 ≤ b.linfMin` to a full prefix `Fin.snoc a b`. -/
theorem exists_three_le_linfMin_isFullPrefix_snoc {n : ℕ} {a : Fin n → GaussianInt}
    (ha : IsRegularPrefix n a) :
    ∃ b : GaussianInt, 3 ≤ b.linfMin ∧ IsFullPrefix (n + 1) (Fin.snoc a b) := by
  obtain ⟨k, hk⟩ := exists_quadrant_range_snoc_eq_square ha
  let u : GaussianInt := ⟨0, -1⟩ ^ k.1
  let b : GaussianInt := u * ⟨-3, 3⟩
  have huC : (u : ℂ) = (-Complex.I) ^ k.1 := by
    dsimp [u]
    induction k.1 with
    | zero => simp [GaussianInt.toComplex_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, GaussianInt.toComplex_mul, ih]
      congr 1; apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  have hmul : Complex.I ^ k.1 * (b : ℂ) = (-3 : ℂ) + (3 : ℂ) * Complex.I := by
    rw [show (b : ℂ) = (u : ℂ) * ((-3 : ℂ) + (3 : ℂ) * Complex.I) by
      dsimp [b]; rw [GaussianInt.toComplex_mul]
      congr 1; apply Complex.ext <;> simp [GaussianInt.re_toComplex, GaussianInt.im_toComplex]]
    rw [huC, ← mul_assoc, ← mul_pow, show Complex.I * -Complex.I = 1 by simp, one_pow, one_mul]
  have hre : (Complex.I ^ k.1 * (b : ℂ)).re ≤ -2 := by rw [hmul]; norm_num
  have him : 2 ≤ (Complex.I ^ k.1 * (b : ℂ)).im := by rw [hmul]; norm_num
  have hlinf : 3 ≤ b.linfMin := by
    dsimp [b, u]; fin_cases k <;> decide
  exact ⟨b, hlinf, (hk b hre him).1⟩

end HurwitzContFract

