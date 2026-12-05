module

public import PaperLib.KnotTheory.Tangle.RationalTangle.Slope

import Mathlib.Tactic.LinearCombination

/-!
# Continued Fractions, Single-Crossing Moves, and Gordon's Obstruction

Right-to-left continued fractions on $\mathbb{P}^1(\mathbb{Q}) = \mathbb{Q} \cup \{\infty\}$
(`WithTop ℚ`), elementary and convergent matrices in $\mathrm{GL}_2(\mathbb{Z})$, zero-elimination,
$\pm 1$-merge, and canonical same-sign expansions for $|q| > 1$, Kanenobu–Murakami and palindromic
continued-fraction classifications of single-crossing moves at $\infty$, and Gordon's cable surgery
obstruction. All results are proved using standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.cfStep`, `PaperLib.KnotTheory.cfElemMatrix`,
  `PaperLib.KnotTheory.rtlContinuedFraction`, `PaperLib.KnotTheory.cfConvergentMatrix`:
  continued-fraction step operator, elementary and convergent matrices in
  $\mathrm{GL}_2(\mathbb{Z})$, and right-to-left continued fractions on
  $\mathbb{Q} \cup \{\infty\}$.
- `PaperLib.KnotTheory.IsSingleCrossingMove`:
  single-crossing rational tangle move relation on projective rational slopes.

## Main results

- `PaperLib.KnotTheory.rtlContinuedFraction_eq_smul_top`:
  matrix-action identity $[L] = C(L) \cdot \infty$.
- `PaperLib.KnotTheory.rtlContinuedFraction_zero_cons`,
  `PaperLib.KnotTheory.rtlContinuedFraction_middle_zero`,
  `PaperLib.KnotTheory.rtlContinuedFraction_one_cons`,
  `PaperLib.KnotTheory.rtlContinuedFraction_neg_one_cons`:
  leading/interior zero-elimination and $\pm 1$-merge simplification rules.
- `PaperLib.KnotTheory.exists_sameSign_rtlContinuedFraction_of_one_lt_abs`:
  canonical nonempty same-sign right-to-left continued-fraction expansion for $|q| > 1$.
- `PaperLib.KnotTheory.IsSingleCrossingMove.symm`,
  `PaperLib.KnotTheory.isSingleCrossingMove_comm`:
  symmetry of the single-crossing-move relation.
- `PaperLib.KnotTheory.isSingleCrossingMove_top_iff`:
  Kanenobu–Murakami classification of single-crossing moves at $\infty$.
- `PaperLib.KnotTheory.isSingleCrossingMove_top_iff_palindromic`:
  palindromic continued-fraction classification of single-crossing moves at $\infty$.
- `PaperLib.KnotTheory.isSingleCrossingMove_one_half_top`,
  `PaperLib.KnotTheory.isSingleCrossingMove_three_eighths_top`,
  `PaperLib.KnotTheory.not_isSingleCrossingMove_seven_eighths_top`,
  `PaperLib.KnotTheory.not_isSingleCrossingMove_two_fifths_top`:
  concrete positive and negative single-crossing-move witnesses.
- `PaperLib.KnotTheory.gordon_cable_slope_ne`:
  Gordon's cable surgery slope obstruction.

## References

- J. H. Conway, *An enumeration of knots and links, and some of their algebraic properties*,
  in *Computational Problems in Abstract Algebra*, Pergamon Press, 1970, pp. 329–358.
  DOI: 10.1016/b978-0-08-012975-4.50034-5.
- I. K. Darcy and D. W. Sumners, *Rational tangle distances on knots and links*,
  Math. Proc. Cambridge Philos. Soc. **128** (2000), no. 3, 497–510.
  DOI: 10.1017/s0305004199004375.
- C. McA. Gordon, *Dehn surgery and satellite knots*,
  Trans. Amer. Math. Soc. **275** (1983), no. 2, 687–708.
  DOI: 10.1090/s0002-9947-1983-0682725-0.
- T. Kanenobu and H. Murakami, *Two-bridge knots with unknotting number one*,
  Proc. Amer. Math. Soc. **98** (1986), no. 3, 499–502.
  DOI: 10.1090/s0002-9939-1986-0857949-8.
- L. H. Kauffman and S. Lambropoulou, *On the classification of rational tangles*,
  Adv. in Appl. Math. **33** (2004), no. 2, 199–237.
  DOI: 10.1016/j.aam.2003.06.002.

## Tags

knot theory, rational tangle, continued fraction, single crossing move, unknotting number,
cable surgery, Gordon obstruction
-/

public section

namespace PaperLib.KnotTheory
open scoped MatrixGroups PaperLib.KnotTheory

section ContinuedFractions

/-- Continued-fraction step operator $\Phi_a(\alpha) = a + \iota(\alpha)$. -/
@[expose] def cfStep (a : ℤ) (α : WithTop ℚ) : WithTop ℚ := ((a : ℚ) : WithTop ℚ) + slopeInv α

lemma cfStep_def (a : ℤ) (α : WithTop ℚ) : cfStep a α = ((a : ℚ) : WithTop ℚ) + slopeInv α := rfl

@[simp, grind =] lemma cfStep_top (a : ℤ) : cfStep a ⊤ = ((a : ℚ) : WithTop ℚ) := by simp [cfStep]

@[simp, grind =] lemma cfStep_zero_right (a : ℤ) : cfStep a 0 = ⊤ := by simp [cfStep]

@[simp, grind =] lemma cfStep_zero_left (α : WithTop ℚ) : cfStep 0 α = slopeInv α := by
  rw [cfStep_def]; rcases slopeInv α with _ | r
  · rfl
  · change (((0 : ℤ) : ℚ) : WithTop ℚ) + (r : WithTop ℚ) = (r : WithTop ℚ)
    rw [← WithTop.coe_add]; simp

private lemma slopeNeg_cfStep (a : ℤ) (α : WithTop ℚ) :
    slopeNeg (cfStep a α) = cfStep (-a) (slopeNeg α) := by
  rw [cfStep_def, cfStep_def, slopeInv_slopeNeg]; rcases slopeInv α with _ | r
  · rfl
  · change slopeNeg (((a : ℚ) : WithTop ℚ) + (r : WithTop ℚ)) =
      (((-a : ℤ) : ℚ) : WithTop ℚ) + slopeNeg (r : WithTop ℚ)
    rw [← WithTop.coe_add, slopeNeg_coe, slopeNeg_coe, ← WithTop.coe_add]; congr 1; push_cast; ring

/-- Elementary continued-fraction matrix $E(a) = \begin{psmallmatrix} a & 1 \\ 1 & 0
\end{psmallmatrix} \in \mathrm{GL}_2(\mathbb{Z})$. -/
@[expose] def cfElemMatrix (a : ℤ) : GL (Fin 2) ℤ where
  val := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else 1) else (if j = 0 then 1 else 0)
  inv := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else -a)
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma cfElemMatrix_val (a : ℤ) : (cfElemMatrix a).val =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else 1) else (if j = 0 then 1 else 0) := rfl

@[simp, grind =] lemma cfElemMatrix_smul (a : ℤ) (α : WithTop ℚ) :
    cfElemMatrix a • α = cfStep a α := by
  induction α using WithTop.recTopCoe with
  | top => simp [cfElemMatrix_val]
  | coe q =>
    by_cases hq : q = 0
    · subst hq; simp [gl2_smul_def, cfElemMatrix_val]
    · have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
      have hq_inv : (q⁻¹ : ℚ) = (q.den : ℚ) / (q.num : ℚ) := by rw [← inv_div, q.num_div_den]
      simp only [gl2_smul_def, cfStep_def, slopeInv_coe_of_ne_zero hq, cfElemMatrix_val,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, slopeNum_coe, slopeDen_coe,
        one_mul, zero_mul, add_zero, homogeneousSlope_of_ne_zero hnum, ← WithTop.coe_add,
        WithTop.coe_inj, hq_inv]
      have hnum_q : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum
      push_cast; field_simp [hnum_q]

/-- Right-to-left continued fraction $[a_1, \dots, a_n] \in \mathbb{Q} \cup \{\infty\}$. -/
@[expose] def rtlContinuedFraction (L : List ℤ) : WithTop ℚ := L.foldl (fun α a ↦ cfStep a α) ⊤

lemma rtlContinuedFraction_def (L : List ℤ) :
    rtlContinuedFraction L = L.foldl (fun α a ↦ cfStep a α) ⊤ := rfl

@[simp, grind =] lemma rtlContinuedFraction_nil : rtlContinuedFraction [] = ⊤ := rfl

@[simp, grind =] lemma rtlContinuedFraction_singleton (a : ℤ) :
    rtlContinuedFraction [a] = ((a : ℚ) : WithTop ℚ) := by simp [rtlContinuedFraction]

lemma rtlContinuedFraction_append_singleton (L : List ℤ) (a : ℤ) :
    rtlContinuedFraction (L ++ [a]) = cfStep a (rtlContinuedFraction L) := by
  simp [rtlContinuedFraction]

/-- Convergent matrix $C(L) \in \mathrm{GL}_2(\mathbb{Z})$ satisfying $C([]) = I_2$ and
$C(a :: L') = C(L') E(a)$. -/
@[expose] def cfConvergentMatrix : List ℤ → GL (Fin 2) ℤ
  | [] => 1 | a :: L => cfConvergentMatrix L * cfElemMatrix a

lemma cfConvergentMatrix_def (L : List ℤ) : cfConvergentMatrix L =
    match L with | [] => 1 | a :: L' => cfConvergentMatrix L' * cfElemMatrix a := by cases L <;> rfl

@[simp, grind =] lemma cfConvergentMatrix_nil : cfConvergentMatrix [] = 1 := rfl

@[simp, grind =] lemma cfConvergentMatrix_cons (a : ℤ) (L : List ℤ) :
    cfConvergentMatrix (a :: L) = cfConvergentMatrix L * cfElemMatrix a := rfl

@[simp, grind =] lemma cfConvergentMatrix_append (L₁ L₂ : List ℤ) :
    cfConvergentMatrix (L₁ ++ L₂) = cfConvergentMatrix L₂ * cfConvergentMatrix L₁ := by
  induction L₁ with | nil => simp | cons a L₁ ih => simp [ih, mul_assoc]

private lemma foldl_cfStep_eq_smul (L : List ℤ) (α : WithTop ℚ) :
    L.foldl (fun β a ↦ cfStep a β) α = cfConvergentMatrix L • α := by
  induction L generalizing α with
  | nil => simp | cons a L ih => simp [List.foldl_cons, ih, mul_smul]

/-- The right-to-left continued fraction $[L]$ equals $C(L) \cdot \infty$. -/
theorem rtlContinuedFraction_eq_smul_top (L : List ℤ) :
    rtlContinuedFraction L = cfConvergentMatrix L • ⊤ := foldl_cfStep_eq_smul L ⊤

lemma rtlContinuedFraction_append (L₁ L₂ : List ℤ) :
    rtlContinuedFraction (L₁ ++ L₂) = cfConvergentMatrix L₂ • rtlContinuedFraction L₁ := by
  rw [rtlContinuedFraction_def, List.foldl_append, ← rtlContinuedFraction_def, foldl_cfStep_eq_smul]

/-- Leading zero-elimination rule $[0, a :: L] = [L]$. -/
@[simp, grind =] theorem rtlContinuedFraction_zero_cons (a : ℤ) (L : List ℤ) :
    rtlContinuedFraction (0 :: a :: L) = rtlContinuedFraction L := by simp [rtlContinuedFraction]

private lemma cfElemMatrix_middle_zero (x y : ℤ) :
    cfElemMatrix y * cfElemMatrix 0 * cfElemMatrix x = cfElemMatrix (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, cfElemMatrix_val, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Interior zero-elimination rule $[L_1, x, 0, y :: L_2] = [L_1, x + y :: L_2]$. -/
theorem rtlContinuedFraction_middle_zero (L₁ L₂ : List ℤ) (x y : ℤ) :
    rtlContinuedFraction (L₁ ++ [x, 0, y] ++ L₂) = rtlContinuedFraction (L₁ ++ [x + y] ++ L₂) := by
  rw [rtlContinuedFraction_eq_smul_top, rtlContinuedFraction_eq_smul_top]; congr 1
  simp only [cfConvergentMatrix_append, cfConvergentMatrix_cons, cfConvergentMatrix_nil, one_mul]
  rw [cfElemMatrix_middle_zero]

/-- Positive unit merge rule $[1, x :: L] = [x + 1 :: L]$. -/
@[simp, grind =] theorem rtlContinuedFraction_one_cons (x : ℤ) (L : List ℤ) :
    rtlContinuedFraction (1 :: x :: L) = rtlContinuedFraction ((x + 1) :: L) := by
  simp only [rtlContinuedFraction, List.foldl_cons, cfStep_top]
  congr 1; rw [cfStep_def, slopeInv_coe_of_ne_zero (by norm_num), ← WithTop.coe_add]
  congr 1; push_cast; norm_num

/-- Negative unit merge rule $[-1, x :: L] = [x - 1 :: L]$. -/
@[simp, grind =] theorem rtlContinuedFraction_neg_one_cons (x : ℤ) (L : List ℤ) :
    rtlContinuedFraction (-1 :: x :: L) = rtlContinuedFraction ((x - 1) :: L) := by
  simp only [rtlContinuedFraction, List.foldl_cons, cfStep_top]
  congr 1; rw [cfStep_def, slopeInv_coe_of_ne_zero (by norm_num), ← WithTop.coe_add]
  congr 1; push_cast; norm_num; ring

private lemma rtlContinuedFraction_map_neg (L : List ℤ) :
    rtlContinuedFraction (L.map (- ·)) = slopeNeg (rtlContinuedFraction L) := by
  have hfold : ∀ (M : List ℤ) (α : WithTop ℚ),
      (M.map (- ·)).foldl (fun β a ↦ cfStep a β) (slopeNeg α) =
        slopeNeg (M.foldl (fun β a ↦ cfStep a β) α) := by
    intro M; induction M with
    | nil => intro α; rfl
    | cons a M ih => intro α; simp [List.foldl_cons, ← slopeNeg_cfStep, ih]
  simpa [rtlContinuedFraction] using hfold L ⊤

private def posCFAux : ℕ → ℕ → ℕ → List ℤ
  | 0, _, _ => []
  | fuel + 1, p, q =>
      if q = 0 then [] else if p % q = 0 then [((p / q : ℕ) : ℤ)]
      else posCFAux fuel q (p % q) ++ [((p / q : ℕ) : ℤ)]

private lemma posCFAux_spec : ∀ {fuel p q : ℕ}, 0 < q → q ≤ fuel → q < p → Nat.Coprime p q →
    (cfConvergentMatrix (posCFAux fuel p q)).val 0 0 = p ∧
      (cfConvergentMatrix (posCFAux fuel p q)).val 1 0 = q ∧
      ∃ hne : posCFAux fuel p q ≠ [],
        (∀ a ∈ posCFAux fuel p q, 0 < a) ∧ 2 ≤ (posCFAux fuel p q).head hne
  | 0, _, _, hq, hle, _, _ => absurd (lt_of_lt_of_le hq hle) (lt_irrefl 0)
  | fuel + 1, p, q, hq, hle, hqp, hcop => by
    dsimp only [posCFAux]; simp only [Nat.ne_of_gt hq, ↓reduceIte]
    split_ifs with hmod
    · have hq1 := Nat.eq_one_of_dvd_coprimes hcop (Nat.dvd_of_mod_eq_zero hmod) dvd_rfl
      subst hq1; refine ⟨by simp [cfElemMatrix_val], by simp [cfElemMatrix_val],
        List.cons_ne_nil _ _, fun a ha ↦ ?_, by simp; omega⟩
      rw [List.mem_singleton] at ha; subst ha; simp; omega
    · have hr_lt : p % q < q := Nat.mod_lt p hq
      have hcop' : Nat.Coprime q (p % q) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
      obtain ⟨h00, h10, hne', hpos', hhead'⟩ :=
        posCFAux_spec (fuel := fuel) (Nat.pos_of_ne_zero hmod) (by omega) hr_lt hcop'
      have hdiv : (q : ℤ) * (p / q : ℕ) + (p % q : ℕ) = p := by exact_mod_cast Nat.div_add_mod p q
      have ⟨hc00, hc10⟩ :
          (cfConvergentMatrix (posCFAux fuel q (p % q) ++ [((p / q : ℕ) : ℤ)])).val 0 0 = p ∧
            (cfConvergentMatrix (posCFAux fuel q (p % q) ++ [((p / q : ℕ) : ℤ)])).val 1 0 = q := by
        rw [cfConvergentMatrix_append, cfConvergentMatrix_cons, cfConvergentMatrix_nil, one_mul]
        simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, cfElemMatrix_val,
          Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, one_mul, h00, h10]
        exact ⟨by linarith, by ring⟩
      refine ⟨hc00, hc10, List.append_ne_nil_of_left_ne_nil hne' _, fun a ha ↦ ?_, ?_⟩
      · rcases List.mem_append.mp ha with ha | ha
        · exact hpos' a ha
        · rw [List.mem_singleton.mp ha]; exact_mod_cast Nat.div_pos (le_of_lt hqp) hq
      · obtain ⟨x, xs, hlist⟩ := List.exists_cons_of_ne_nil hne'
        simpa [hlist] using hhead'

/-- Every rational $q \in \mathbb{Q}$ with $|q| > 1$ admits a nonempty strictly same-sign
right-to-left continued-fraction expansion $[a_1, \dots, a_m] = q$ with $|a_1| \ge 2$. -/
theorem exists_sameSign_rtlContinuedFraction_of_one_lt_abs {q : ℚ} (hq : 1 < |q|) :
    ∃ (L : List ℤ) (hL : L ≠ []), ((∀ a ∈ L, 0 < a) ∨ (∀ a ∈ L, a < 0)) ∧
      2 ≤ |L.head hL| ∧ rtlContinuedFraction L = (q : WithTop ℚ) := by
  have hpos_case : ∀ {r : ℚ}, 1 < r → ∃ (L : List ℤ) (hL : L ≠ []),
      (∀ a ∈ L, 0 < a) ∧ 2 ≤ L.head hL ∧ rtlContinuedFraction L = (r : WithTop ℚ) := by
    intro r hr
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr (lt_trans zero_lt_one hr)
    let p : ℕ := r.num.natAbs
    have hp_cast : (p : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    have hqp : r.den < p := by
      have h1 : (r.den : ℚ) < (r.num : ℚ) := by
        rwa [← r.num_div_den, lt_div_iff₀ (Nat.cast_pos.mpr r.den_pos), one_mul] at hr
      have h2 : (r.den : ℤ) < r.num := by exact_mod_cast h1
      omega
    obtain ⟨h00, h10, hne, hall, hhead⟩ := posCFAux_spec r.den_pos le_rfl hqp r.reduced
    refine ⟨posCFAux r.den p r.den, hne, hall, hhead, ?_⟩
    rw [rtlContinuedFraction_eq_smul_top, gl2_smul_top, h00, h10, hp_cast,
      homogeneousSlope_of_ne_zero (Nat.cast_ne_zero.mpr r.den_nz)]
    exact congrArg WithTop.some (by simpa using r.num_div_den)
  rcases lt_abs.mp hq with hgt | hlt
  · obtain ⟨L, hL, hall, hhead, hval⟩ := hpos_case hgt
    exact ⟨L, hL, Or.inl hall, le_trans hhead (le_abs_self _), hval⟩
  · obtain ⟨L, hL, hall, hhead, hval⟩ := hpos_case (r := -q) (by linarith)
    have hL' : L.map (- ·) ≠ [] := by simp [hL]
    refine ⟨L.map (- ·), hL', Or.inr fun a ha ↦ ?_, ?_,
      by rw [rtlContinuedFraction_map_neg, hval, slopeNeg_coe, neg_neg]⟩
    · rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; linarith [hall b hb]
    · have hhead_neg : (L.map (- ·)).head hL' = -(L.head hL) := by
        cases L with | nil => exact absurd rfl hL | cons _ _ => rfl
      rw [hhead_neg, abs_neg]; exact le_trans hhead (le_abs_self _)

end ContinuedFractions

section SingleCrossingMoves

private lemma gcd_eq_one_of_bezout {p q u v : ℤ} (h : u * p + v * q = 1) : Int.gcd p q = 1 :=
  Nat.eq_one_of_dvd_one <| by
    simpa [h] using Int.natAbs_dvd_natAbs.mpr (dvd_add
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left p q) u)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right p q) v))

private lemma bezout_swap {p q : ℤ} (h : Int.gcd p q = 1) : p.gcdA q * p + p.gcdB q * q = 1 := by
  have hab : p * p.gcdA q + q * p.gcdB q = 1 := by simpa [h] using (Int.gcd_eq_gcd_ab p q).symm
  linear_combination hab

private lemma gl2_det_cases (g : GL (Fin 2) ℤ) : g.val.det = 1 ∨ g.val.det = -1 := by
  have : (g.val.det).natAbs = 1 :=
    Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
  omega

private lemma gl2_det_sq (g : GL (Fin 2) ℤ) : g.val.det * g.val.det = 1 := by
  rcases gl2_det_cases g with h | h <;> simp [h]

private lemma gl2_inv_val (g : GL (Fin 2) ℤ) : g⁻¹.val = Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then g.val.det * g.val 1 1 else -g.val.det * g.val 0 1)
      else (if j = 0 then -g.val.det * g.val 1 0 else g.val.det * g.val 0 0)) := by
  have hdet := (Matrix.det_fin_two g.val).symm; have hsq := gl2_det_sq g
  have hmul : g.val * Matrix.of (fun i j ↦
      if i = 0 then (if j = 0 then g.val.det * g.val 1 1 else -g.val.det * g.val 0 1)
      else (if j = 0 then -g.val.det * g.val 1 0 else g.val.det * g.val 0 0)) = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first | linear_combination g.val.det * hdet + hsq | ring
  calc g⁻¹.val = g⁻¹.val * (g.val * _) := by rw [hmul, mul_one]
    _ = (g.inv * g.val) * _ := by rw [mul_assoc]; rfl
    _ = _ := by rw [g.inv_val, one_mul]

private def bezoutGL2 (u v p q : ℤ) (h : u * p + v * q = 1) : GL (Fin 2) ℤ where
  val := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then u else v) else (if j = 0 then -q else p)
  inv := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then p else -v) else (if j = 0 then q else u)
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> first | linear_combination h | ring
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> first | linear_combination h | ring

private lemma bezoutGL2_smul_eq_top {u v p q : ℤ} (h : u * p + v * q = 1) :
    bezoutGL2 u v p q h • homogeneousSlope p q = ⊤ := by
  rw [gl2_smul_homogeneousSlope _ (gcd_eq_one_of_bezout h)]
  change homogeneousSlope (u * p + v * q) (-q * p + p * q) = ⊤
  have h0 : -q * p + p * q = 0 := by ring
  rw [h, h0, homogeneousSlope_zero_right]

/-- Single-crossing-move relation on projective rational slopes. -/
def IsSingleCrossingMove (α β : WithTop ℚ) : Prop :=
  ∃ (g : GL (Fin 2) ℤ) (r s : ℤ), Int.gcd r s = 1 ∧ 1 ≤ s ∧ g • β = ⊤ ∧
    (g • α = homogeneousSlope (2 * r * s + 1) (2 * s ^ 2) ∨
      g • α = homogeneousSlope (2 * r * s - 1) (2 * s ^ 2))

lemma isSingleCrossingMove_def (α β : WithTop ℚ) :
    IsSingleCrossingMove α β = (∃ (g : GL (Fin 2) ℤ) (r s : ℤ),
      Int.gcd r s = 1 ∧ 1 ≤ s ∧ g • β = ⊤ ∧
        (g • α = homogeneousSlope (2 * r * s + 1) (2 * s ^ 2) ∨
          g • α = homogeneousSlope (2 * r * s - 1) (2 * s ^ 2))) := by
  rw [IsSingleCrossingMove]

@[grind =] lemma isSingleCrossingMove_iff (α β : WithTop ℚ) :
    IsSingleCrossingMove α β ↔ ∃ (g : GL (Fin 2) ℤ) (r s : ℤ),
      Int.gcd r s = 1 ∧ 1 ≤ s ∧ g • β = ⊤ ∧
        (g • α = homogeneousSlope (2 * r * s + 1) (2 * s ^ 2) ∨
          g • α = homogeneousSlope (2 * r * s - 1) (2 * s ^ 2)) := Iff.rfl

private lemma gcd_two_mul_sq (r s ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Int.gcd (2 * r * s + ε) (2 * s ^ 2) = 1 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> rfl
  exact gcd_eq_one_of_bezout (u := -(2 * r * s - ε)) (v := 2 * r ^ 2) (by linear_combination hε2)

private lemma bezout_gl2_shift {u v r₀ s ε : ℤ} (hs : 1 ≤ s) (hbez : u * r₀ + v * s = 1)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ G : GL (Fin 2) ℤ, G • (((r₀ : ℚ) / (s : ℚ) : ℚ) : WithTop ℚ) = ⊤ ∧
      G • ((((r₀ : ℚ) / (s : ℚ) + 2 * ε : ℚ)) : WithTop ℚ) =
        homogeneousSlope (2 * (-u) * s - ε) (2 * s ^ 2) := by
  have hs_ne : s ≠ 0 := by omega
  have hcop_sh : Int.gcd (r₀ + 2 * ε * s) s = 1 :=
    gcd_eq_one_of_bezout (u := u) (v := v - 2 * ε * u) (by linear_combination hbez)
  refine ⟨bezoutGL2 u v r₀ s hbez, ?_, ?_⟩
  · rw [← homogeneousSlope_of_ne_zero hs_ne r₀]; exact bezoutGL2_smul_eq_top hbez
  · have hsh : ((((r₀ : ℚ) / (s : ℚ) + 2 * ε : ℚ)) : WithTop ℚ) =
        homogeneousSlope (r₀ + 2 * ε * s) s := by
      rw [homogeneousSlope_of_ne_zero hs_ne, WithTop.coe_inj]
      have hs_q : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs_ne
      push_cast; field_simp [hs_q]
    rw [hsh, gl2_smul_homogeneousSlope _ hcop_sh]
    change homogeneousSlope (u * (r₀ + 2 * ε * s) + v * s) ((-s) * (r₀ + 2 * ε * s) + r₀ * s) = _
    have hn : u * (r₀ + 2 * ε * s) + v * s = 1 + 2 * ε * u * s := by linear_combination hbez
    have hd : (-s) * (r₀ + 2 * ε * s) + r₀ * s = -2 * ε * s ^ 2 := by ring
    rw [hn, hd]; rcases hε with rfl | rfl
    · rw [← homogeneousSlope_neg_neg]; congr 1 <;> ring
    · congr 1; ring

private lemma isSingleCrossingMove_iff_exists_gl2_shift (α β : WithTop ℚ) :
    IsSingleCrossingMove α β ↔ ∃ (h : GL (Fin 2) ℤ) (γ : ℚ) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ α = h • (((γ + 2 * ε : ℚ) : WithTop ℚ)) ∧ β = h • (γ : WithTop ℚ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, r, s, hrs, hs, hβ, hα⟩
    have hbez : (-r) * (-r).gcdA s + ((-r).gcdB s) * s = 1 := by
      have hab := bezout_swap (show Int.gcd (-r) s = 1 by simpa using hrs)
      linear_combination hab
    obtain ⟨ε, hε, hαε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        g • α = homogeneousSlope (2 * r * s - ε) (2 * s ^ 2) := by
      rcases hα with hp | hn
      · exact ⟨-1, Or.inr rfl, hp⟩
      · exact ⟨1, Or.inl rfl, hn⟩
    obtain ⟨G, hG₀, hG₁⟩ := bezout_gl2_shift hs hbez hε
    refine ⟨g⁻¹ * G, ((-r).gcdA s : ℚ) / (s : ℚ), ε, hε, ?_,
      by symm; rw [mul_smul, inv_smul_eq_iff, hβ, hG₀]⟩
    symm; rw [mul_smul, inv_smul_eq_iff, hαε, hG₁]; congr 1; ring
  · rintro ⟨h, γ, ε, hε, rfl, rfl⟩
    let r₀ := γ.num; let s : ℤ := γ.den
    have hs : 1 ≤ s := Nat.one_le_cast.mpr γ.den_pos
    have hbez : r₀.gcdA s * r₀ + r₀.gcdB s * s = 1 := bezout_swap γ.reduced
    have hcop_u : Int.gcd (-r₀.gcdA s) s = 1 :=
      gcd_eq_one_of_bezout (u := -r₀) (v := r₀.gcdB s) (by linear_combination hbez)
    obtain ⟨G, hG₀, hG₁⟩ := bezout_gl2_shift hs hbez hε
    have hγ : ((r₀ : ℚ) / (s : ℚ) : ℚ) = γ := γ.num_div_den
    rw [hγ] at hG₀ hG₁
    refine ⟨G * h⁻¹, -r₀.gcdA s, s, hcop_u, hs, by rw [mul_smul, inv_smul_smul, hG₀], ?_⟩
    rw [mul_smul, inv_smul_smul, hG₁]
    rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by congr 1)

/-- Symmetry of the single-crossing-move relation on projective slopes. -/
theorem IsSingleCrossingMove.symm {α β : WithTop ℚ} (h : IsSingleCrossingMove α β) :
    IsSingleCrossingMove β α := by
  obtain ⟨g, γ, ε, hε, rfl, rfl⟩ := (isSingleCrossingMove_iff_exists_gl2_shift α β).mp h
  refine (isSingleCrossingMove_iff_exists_gl2_shift _ _).mpr
    ⟨g, γ + 2 * ε, -ε, by rcases hε with rfl | rfl <;> simp, by congr 2; push_cast; ring, rfl⟩

/-- Commutativity equivalence for `PaperLib.KnotTheory.IsSingleCrossingMove`. -/
theorem isSingleCrossingMove_comm {α β : WithTop ℚ} :
    IsSingleCrossingMove α β ↔ IsSingleCrossingMove β α :=
  ⟨IsSingleCrossingMove.symm, IsSingleCrossingMove.symm⟩

/-- Kanenobu–Murakami classification at $\infty$. -/
theorem isSingleCrossingMove_top_iff (α : WithTop ℚ) :
    IsSingleCrossingMove α ⊤ ↔ ∃ r s : ℤ, Int.gcd r s = 1 ∧ 1 ≤ s ∧
      (α = homogeneousSlope (2 * r * s + 1) (2 * s ^ 2) ∨
        α = homogeneousSlope (2 * r * s - 1) (2 * s ^ 2)) := by
  refine ⟨?_, fun ⟨r, s, hrs, hs, hα⟩ ↦ ⟨1, r, s, hrs, hs, one_smul _ _, by simpa using hα⟩⟩
  rintro ⟨g, r, s, hrs, hs, htop, hα⟩
  let M := g⁻¹
  have hMtop : M • (⊤ : WithTop ℚ) = ⊤ := by rw [inv_smul_eq_iff, htop]
  rw [gl2_smul_top] at hMtop
  have hM10 : M.val 1 0 = 0 := by
    by_contra hne; rw [homogeneousSlope_of_ne_zero hne] at hMtop; exact WithTop.coe_ne_top hMtop
  have hdet_unit : (M.val.det).natAbs = 1 :=
    Int.natAbs_of_isUnit ((Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit)
  rw [Matrix.det_fin_two, hM10, mul_zero, sub_zero, Int.natAbs_mul] at hdet_unit
  have hM00_abs := Nat.eq_one_of_mul_eq_one_right hdet_unit
  have hM11_abs := Nat.eq_one_of_mul_eq_one_left hdet_unit
  have hM11_cases : M.val 1 1 = 1 ∨ M.val 1 1 = -1 := by omega
  have hM11_sq : M.val 1 1 * M.val 1 1 = 1 := by rcases hM11_cases with h1 | h1 <;> simp [h1]
  let a := M.val 1 1 * M.val 0 0; let b := M.val 1 1 * M.val 0 1
  have ha_cases : a = 1 ∨ a = -1 := by
    have hc0 : M.val 0 0 = 1 ∨ M.val 0 0 = -1 := by omega
    rcases hc0 with h0 | h0 <;> rcases hM11_cases with h1 | h1 <;> simp [a, h0, h1]
  have ha_sq : a * a = 1 := by rcases ha_cases with h1 | h1 <;> simp [h1]
  let r' := a * r + b * s
  have hr'_cop : Int.gcd r' s = 1 := gcd_eq_one_of_bezout (u := a * r.gcdA s)
    (v := r.gcdB s - a * b * r.gcdA s)
    (by have hb := bezout_swap hrs; dsimp [r']; linear_combination r * r.gcdA s * ha_sq + hb)
  obtain ⟨η, hη, hαη⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      g • α = homogeneousSlope (2 * r * s + η) (2 * s ^ 2) := by
    rcases hα with hp | hn
    · exact ⟨1, Or.inl rfl, hp⟩
    · exact ⟨-1, Or.inr rfl, hn⟩
  have hα_eq : α = homogeneousSlope (2 * r' * s + a * η) (2 * s ^ 2) := by
    calc α = M • (g • α) := by simp [M]
      _ = M • homogeneousSlope (2 * r * s + η) (2 * s ^ 2) := by rw [hαη]
      _ = _ := by
        rw [gl2_smul_homogeneousSlope M (gcd_two_mul_sq r s η hη), hM10, zero_mul, zero_add]
        have hsc : ∀ x y : ℤ,
            homogeneousSlope x y = homogeneousSlope (M.val 1 1 * x) (M.val 1 1 * y) := by
          intro x y; rcases hM11_cases with h1 | h1 <;> simp [h1]
        rw [hsc]; congr 1
        · dsimp [r', a, b]; ring
        · linear_combination 2 * s ^ 2 * hM11_sq
  refine ⟨r', s, hr'_cop, hs, ?_⟩
  rcases ha_cases with ha1 | ha1 <;> rcases hη with rfl | rfl <;> rw [hα_eq, ha1]
  · exact Or.inl (by congr 1)
  · exact Or.inr (by congr 1)
  · exact Or.inr (by congr 1)
  · exact Or.inl (by congr 1)

private def swapGL2 : GL (Fin 2) ℤ := cfElemMatrix 0

private lemma swapGL2_mul_self : swapGL2 * swapGL2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapGL2, Units.val_mul, cfElemMatrix_val, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cfElemMatrix_neg_eq_conj (x : ℤ) :
    cfElemMatrix (-x) = swapGL2 * (cfElemMatrix x)⁻¹ * swapGL2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapGL2, Units.val_mul, cfElemMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cfConvergentMatrix_map_neg_reverse (c : List ℤ) :
    cfConvergentMatrix ((c.map (- ·)).reverse) = swapGL2 * (cfConvergentMatrix c)⁻¹ * swapGL2 := by
  induction c with
  | nil => simpa using swapGL2_mul_self.symm
  | cons x c ih =>
    simp only [List.map_cons, List.reverse_cons, cfConvergentMatrix_append,
      cfConvergentMatrix_cons, cfConvergentMatrix_nil, one_mul, mul_inv_rev]
    rw [cfElemMatrix_neg_eq_conj, ih]
    calc swapGL2 * (cfElemMatrix x)⁻¹ * swapGL2 * (swapGL2 * (cfConvergentMatrix c)⁻¹ * swapGL2)
        = swapGL2 * ((cfElemMatrix x)⁻¹ * (swapGL2 * swapGL2) * (cfConvergentMatrix c)⁻¹) *
            swapGL2 := by simp [mul_assoc]
      _ = swapGL2 * ((cfElemMatrix x)⁻¹ * (cfConvergentMatrix c)⁻¹) * swapGL2 := by
            rw [swapGL2_mul_self, mul_one]

private lemma cfConvergentMatrix_reverse_val (d : List ℤ) :
    (cfConvergentMatrix d.reverse).val = (cfConvergentMatrix d).val.transpose := by
  have helem : ∀ x : ℤ, (cfElemMatrix x).val.transpose = (cfElemMatrix x).val := by
    intro x; ext i j; fin_cases i <;> fin_cases j <;> rfl
  induction d with
  | nil => simp
  | cons x d ih => simp [List.reverse_cons, Units.val_mul, Matrix.transpose_mul, helem, ih]

private lemma rtlContinuedFraction_palindromic_zero (c : List ℤ) (a : ℤ) :
    rtlContinuedFraction (c ++ [0] ++ (c.map (- ·)).reverse ++ [a]) = ⊤ := by
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c x ih =>
    have hlist : (c ++ [x]) ++ [0] ++ ((c ++ [x]).map (- ·)).reverse ++ [a] =
        c ++ [x, 0, -x] ++ ((c.map (- ·)).reverse ++ [a]) := by simp [List.append_assoc]
    rw [hlist, rtlContinuedFraction_middle_zero]; simpa [List.append_assoc] using ih

private lemma palindromic_eval (c : List ℤ) (a ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    rtlContinuedFraction (c ++ [2 * ε] ++ (c.map (- ·)).reverse ++ [a]) =
      homogeneousSlope (2 * (cfConvergentMatrix c).val 0 0 *
        (a * (cfConvergentMatrix c).val 0 0 - (cfConvergentMatrix c).val 0 1) +
          ε * (cfConvergentMatrix c).val.det) (2 * (cfConvergentMatrix c).val 0 0 ^ 2) := by
  let g := cfConvergentMatrix c; let P := g.val
  have hδ_cases := gl2_det_cases g; have hδ_sq := gl2_det_sq g
  have hdet_eq := (Matrix.det_fin_two P).symm; have hinv_val := gl2_inv_val g
  have hmat : cfConvergentMatrix (c ++ [2 * ε] ++ (c.map (- ·)).reverse ++ [a]) =
      cfElemMatrix a * (swapGL2 * g⁻¹ * swapGL2) * cfElemMatrix (2 * ε) * g := by
    simp [g, cfConvergentMatrix_append, cfConvergentMatrix_map_neg_reverse, mul_assoc]
  rw [rtlContinuedFraction_eq_smul_top, hmat, gl2_smul_top]
  let M := (cfElemMatrix a * (swapGL2 * g⁻¹ * swapGL2) * cfElemMatrix (2 * ε) * g).val
  have ⟨hM00, hM10⟩ : M 0 0 = 2 * ε * P.det * P 0 0 * (a * P 0 0 - P 0 1) + 1 ∧
      M 1 0 = 2 * ε * P.det * P 0 0 ^ 2 := by
    dsimp [M, P] at hinv_val ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two, swapGL2, cfElemMatrix_val, hinv_val,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero, zero_mul,
      zero_add, one_mul, mul_one]
    exact ⟨by linear_combination P.det * hdet_eq + hδ_sq, by ring⟩
  change homogeneousSlope (M 0 0) (M 1 0) =
    homogeneousSlope (2 * P 0 0 * (a * P 0 0 - P 0 1) + ε * P.det) (2 * P 0 0 ^ 2)
  rw [hM00, hM10]
  have hsign : ε * P.det = 1 ∨ ε * P.det = -1 := by
    rcases hε with rfl | rfl <;> rcases hδ_cases with h1 | h1 <;> simp [P, h1]
  rcases hsign with hs | hs
  · have hn : 2 * ε * P.det * P 0 0 * (a * P 0 0 - P 0 1) + 1 =
        2 * P 0 0 * (a * P 0 0 - P 0 1) + 1 := by
      linear_combination 2 * P 0 0 * (a * P 0 0 - P 0 1) * hs
    have hd : 2 * ε * P.det * P 0 0 ^ 2 = 2 * P 0 0 ^ 2 := by linear_combination 2 * P 0 0 ^ 2 * hs
    rw [hs, hn, hd]
  · rw [hs, ← homogeneousSlope_neg_neg]
    congr 1 <;> [linear_combination -2 * P 0 0 * (a * P 0 0 - P 0 1) * hs;
      linear_combination -2 * P 0 0 ^ 2 * hs]

/-- Palindromic continued-fraction classification at $\infty$. -/
theorem isSingleCrossingMove_top_iff_palindromic (α : WithTop ℚ) :
    IsSingleCrossingMove α ⊤ ↔ ∃ (c : List ℤ) (a ε : ℤ),
      rtlContinuedFraction c ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
        α = rtlContinuedFraction (c ++ [2 * ε] ++ (c.map (- ·)).reverse ++ [a]) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨r, s, hrs, hs, hα⟩ := (isSingleCrossingMove_top_iff α).mp h
    obtain ⟨η, hη, rfl⟩ : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
        α = homogeneousSlope (2 * r * s + η) (2 * s ^ 2) := by
      rcases hα with hp | hn
      · exact ⟨1, Or.inl rfl, hp⟩
      · exact ⟨-1, Or.inr rfl, hn⟩
    by_cases hs1 : s = 1
    · subst hs1; exact ⟨[], r, η, by simp, hη, by rw [palindromic_eval [] r η hη]; simp⟩
    · have hs_pos : 0 < s := by omega
      let m : ℤ := (-r) % s
      have hdiv := Int.emod_add_mul_ediv (-r) s
      have hbez_neg := bezout_swap (show Int.gcd (-r) s = 1 by simpa using hrs)
      have hm_cop : Int.gcd m s = 1 := gcd_eq_one_of_bezout (u := (-r).gcdA s)
        (v := (-r).gcdB s + ((-r) / s) * (-r).gcdA s)
        (by dsimp [m]; linear_combination (-r).gcdA s * hdiv + hbez_neg)
      have hm_ne : m ≠ 0 := fun h0 ↦ by
        have : s.natAbs = 1 := by simpa [h0] using hm_cop
        omega
      have hm_nonneg : 0 ≤ m := Int.emod_nonneg (-r) (ne_of_gt hs_pos)
      have hm_lt : m.natAbs < s.natAbs := by have := Int.emod_lt_of_pos (-r) hs_pos; omega
      have hcop_nat : Nat.Coprime s.natAbs m.natAbs := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact hm_cop
      let c := (posCFAux m.natAbs s.natAbs m.natAbs).reverse
      obtain ⟨hd00, hd10, _⟩ := posCFAux_spec (Int.natAbs_pos.mpr hm_ne) le_rfl hm_lt hcop_nat
      let P := (cfConvergentMatrix c).val
      have hP00 : P 0 0 = s := by
        dsimp [P, c]; rw [cfConvergentMatrix_reverse_val, Matrix.transpose_apply, hd00,
          Int.natAbs_of_nonneg (le_of_lt hs_pos)]
      have hP01 : P 0 1 = m := by
        dsimp [P, c]; rw [cfConvergentMatrix_reverse_val, Matrix.transpose_apply, hd10,
          Int.natAbs_of_nonneg hm_nonneg]
      have hc_ne_zero : rtlContinuedFraction c ≠ 0 := by
        rw [rtlContinuedFraction_eq_smul_top, gl2_smul_top]
        change homogeneousSlope (P 0 0) (P 1 0) ≠ 0; rw [hP00]
        by_cases h10 : P 1 0 = 0
        · simp [h10]
        · rw [homogeneousSlope_of_ne_zero h10]; intro hzero
          exact Int.cast_ne_zero.mpr (ne_of_gt hs_pos)
            ((div_eq_zero_iff.mp (WithTop.coe_inj.mp hzero)).resolve_right
              (Int.cast_ne_zero.mpr h10))
      let a : ℤ := -((-r) / s)
      have har : a * s - m = r := by dsimp [a, m]; linear_combination -hdiv
      have hδ_cases := gl2_det_cases (cfConvergentMatrix c)
      have hε : η * P.det = 1 ∨ η * P.det = -1 := by
        rcases hη with rfl | rfl <;> rcases hδ_cases with h1 | h1 <;> simp [P, h1]
      have hεδ : η * P.det * P.det = η := by rcases hδ_cases with h1 | h1 <;> simp [P, h1]
      refine ⟨c, a, η * P.det, hc_ne_zero, hε, ?_⟩
      rw [palindromic_eval c a (η * P.det) hε]
      change homogeneousSlope (2 * r * s + η) (2 * s ^ 2) =
        homogeneousSlope (2 * P 0 0 * (a * P 0 0 - P 0 1) + η * P.det * P.det) (2 * P 0 0 ^ 2)
      rw [hP00, hP01, hεδ]; congr 1; linear_combination 2 * s * har.symm
  · rintro ⟨c, a, ε, hc, hε, rfl⟩
    let L₂ := (c.map (- ·)).reverse ++ [a]
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (mt slopeInv_eq_top_iff.mp hc)
    refine (isSingleCrossingMove_iff_exists_gl2_shift _ _).mpr
      ⟨cfConvergentMatrix L₂, γ, ε, hε, ?_, ?_⟩
    · have h1 : c ++ [2 * ε] ++ (c.map (- ·)).reverse ++ [a] = (c ++ [2 * ε]) ++ L₂ := by
        simp [L₂, List.append_assoc]
      rw [h1, rtlContinuedFraction_append, rtlContinuedFraction_append_singleton, cfStep_def, ← hγ,
        ← WithTop.coe_add]
      congr 2; push_cast; ring
    · have h0 : rtlContinuedFraction ((c ++ [0]) ++ L₂) = ⊤ := by
        simpa [L₂, List.append_assoc] using rtlContinuedFraction_palindromic_zero c a
      rw [rtlContinuedFraction_append, rtlContinuedFraction_append_singleton,
        cfStep_zero_left, ← hγ] at h0
      exact h0.symm

/-- Concrete positive witness: $1/2$ is related to $\infty$ by a single crossing move. -/
theorem isSingleCrossingMove_one_half_top : IsSingleCrossingMove ((1 / 2 : ℚ) : WithTop ℚ) ⊤ := by
  rw [isSingleCrossingMove_top_iff]; refine ⟨0, 1, by decide, le_rfl, Or.inl ?_⟩
  rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num

/-- Concrete positive witness: $3/8$ is related to $\infty$ by a single crossing move. -/
theorem isSingleCrossingMove_three_eighths_top :
    IsSingleCrossingMove ((3 / 8 : ℚ) : WithTop ℚ) ⊤ := by
  rw [isSingleCrossingMove_top_iff]
  exact ⟨1, 2, by decide, by omega,
    Or.inr (by rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num)⟩

/-- Concrete negative witness: $7/8$ is not related to $\infty$ by a single crossing move. -/
theorem not_isSingleCrossingMove_seven_eighths_top :
    ¬ IsSingleCrossingMove ((7 / 8 : ℚ) : WithTop ℚ) ⊤ := by
  rw [isSingleCrossingMove_top_iff]; rintro ⟨r, s, hrs, _, h78⟩
  have hhom : ((7 / 8 : ℚ) : WithTop ℚ) = homogeneousSlope 7 8 := by
    rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num
  rw [hhom] at h78; rcases h78 with hpos | hneg
  · rcases (homogeneousSlope_eq_iff (by decide)
      (gcd_two_mul_sq r s 1 (Or.inl rfl))).mp hpos with ⟨_, hd⟩ | ⟨_, hd⟩ <;> [skip; nlinarith]
    have hs2 : s = 2 := by nlinarith
    subst hs2; omega
  · rcases (homogeneousSlope_eq_iff (by decide)
      (gcd_two_mul_sq r s (-1) (Or.inr rfl))).mp hneg with ⟨_, hd⟩ | ⟨_, hd⟩ <;> [skip; nlinarith]
    have hs2 : s = 2 := by nlinarith
    have hr2 : r = 2 := by subst hs2; omega
    subst hs2; subst hr2; exact absurd hrs (by decide)

/-- Concrete negative witness: $2/5$ is not related to $\infty$ by a single crossing move. -/
theorem not_isSingleCrossingMove_two_fifths_top :
    ¬ IsSingleCrossingMove ((2 / 5 : ℚ) : WithTop ℚ) ⊤ := by
  rw [isSingleCrossingMove_top_iff]; rintro ⟨r, s, _, _, h25⟩
  have hhom : ((2 / 5 : ℚ) : WithTop ℚ) = homogeneousSlope 2 5 := by
    rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num
  rw [hhom] at h25; rcases h25 with hpos | hneg
  · rcases (homogeneousSlope_eq_iff (by decide)
      (gcd_two_mul_sq r s 1 (Or.inl rfl))).mp hpos with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
  · rcases (homogeneousSlope_eq_iff (by decide)
      (gcd_two_mul_sq r s (-1) (Or.inr rfl))).mp hneg with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega

/-- Gordon's cable surgery obstruction. -/
theorem gordon_cable_slope_ne {p q n p₁ q₁ n₁ ε ε₁ : ℤ}
    (hq : 2 ≤ q) (hpq : Int.gcd p q = 1) (hn : 2 ≤ n) (hn₁ : 1 ≤ n₁)
    (hε : ε = 1 ∨ ε = -1) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) :
    homogeneousSlope (n₁ * p₁ * q₁ + ε₁) n₁ ≠
      homogeneousSlope (n * p * q + ε) (n * q ^ 2) := by
  have hcop₁ : Int.gcd (n₁ * p₁ * q₁ + ε₁) n₁ = 1 := by
    have hε₁_sq : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> rfl
    exact gcd_eq_one_of_bezout (u := ε₁) (v := -ε₁ * p₁ * q₁) (by linear_combination hε₁_sq)
  have hcop₂ : Int.gcd (n * p * q + ε) (n * q ^ 2) = 1 := by
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> rfl
    exact gcd_eq_one_of_bezout (u := ε - n * p * q) (v := n * p ^ 2) (by linear_combination hε_sq)
  intro heq
  rcases (homogeneousSlope_eq_iff hcop₁ hcop₂).mp heq with ⟨hn_eq, hd_eq⟩ | ⟨_, hd_eq⟩
  · subst hd_eq
    have hdiff : n * q * (q * p₁ * q₁ - p) = ε - ε₁ := by linear_combination hn_eq
    have _hnq : 4 ≤ n * q := by nlinarith
    have hε_bdd : -2 ≤ ε - ε₁ ∧ ε - ε₁ ≤ 2 := by
      rcases hε with rfl | rfl <;> rcases hε₁ with rfl | rfl <;> omega
    have hzero : q * p₁ * q₁ - p = 0 := by
      rcases lt_trichotomy (q * p₁ * q₁ - p) 0 with _ | h0 | _ <;> [nlinarith; exact h0; nlinarith]
    have hq_dvd : q.natAbs ∣ Int.gcd p q :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨p₁ * q₁, by linear_combination -hzero⟩) dvd_rfl
    rw [hpq] at hq_dvd; have := Nat.eq_one_of_dvd_one hq_dvd; omega
  · nlinarith

end SingleCrossingMoves

end PaperLib.KnotTheory
