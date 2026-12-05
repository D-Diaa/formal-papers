module

public import PaperLib.KnotTheory.Homfly.Parity

import PaperLib.KnotTheory.Homfly.HeckeFiltration

/-!
# Lickorish–Millett Pole Bounds, Quantum-Dimension Divisibility, and Morton's z-Degree Bound

Sharp lower and upper $z$-degree bounds and negative-$z$ quantum-dimension divisibility for the
integral, universal commutative-ring, and field-level HOMFLY-PT polynomials of closed braids,
proved via the writhe-twisted Hecke–HOMFLY evaluation on $(\mathbb{Z}[X])[B_{n + 1}]$ together with
the reflection-distance filtration, Jones's symmetric-group coset factorization, and the
word-length filtration from `PaperLib.KnotTheory.Homfly.HeckeFiltration`.

## Main declarations

- `TauCeti.MarkovBraid.homflyZSlice_intReducedHomfly_eq_zero_of_lt`,
  `TauCeti.MarkovBraid.homflyZSlice_ringReducedHomfly_eq_zero_of_lt`,
  `TauCeti.MarkovBraid.coeff_coeff_ringReducedHomfly_eq_zero_of_lt_z`,
  `TauCeti.MarkovBraid.homflyZSlice_reducedHomfly_eq_zero_of_lt`,
  `TauCeti.MarkovBraid.homflyZSlice_ringHomfly_eq_zero_of_lt`: Lickorish–Millett minimum
  $z$-exponent bounds over $\mathbb{Z}$, commutative rings, and fields.
- `TauCeti.MarkovBraid.T_one_sub_T_neg_one_pow_dvd_homflyZSlice_intReducedHomfly`,
  `TauCeti.MarkovBraid.T_one_sub_T_neg_one_pow_dvd_homflyZSlice_ringReducedHomfly`,
  `TauCeti.MarkovBraid.T_one_sub_T_neg_one_pow_dvd_homflyZSlice_neg_nat_ringReducedHomfly`,
  `TauCeti.MarkovBraid.T_one_sub_T_neg_one_dvd_homflyZSlice_intReducedHomfly_of_neg`,
  `TauCeti.MarkovBraid.T_one_sub_T_neg_one_dvd_homflyZSlice_ringReducedHomfly_of_neg`:
  $(a - a^{-1})^r$ divisibility of negative-$z$ slices over $\mathbb{Z}$ and commutative rings.
- `TauCeti.MarkovBraid.IsKnot.homflyZSlice_intReducedHomfly_eq_zero_of_neg`,
  `TauCeti.MarkovBraid.IsKnot.homflyZSlice_ringReducedHomfly_eq_zero_of_neg`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_intReducedHomfly`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_ringReducedHomfly`,
  `TauCeti.MarkovBraid.IsKnot.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_reducedHomfly`:
  knot non-negativity in $z$ and exact $z^2$-polynomial reconstruction via `homflyEvenZCompress`.
- `TauCeti.MarkovBraid.homflyZSlice_intReducedHomfly_toBraid_eq_zero_of_gt`,
  `TauCeti.MarkovBraid.homflyZSlice_ringReducedHomfly_toBraid_eq_zero_of_gt`,
  `TauCeti.MarkovBraid.coeff_coeff_ringReducedHomfly_toBraid_eq_zero_of_gt_z`,
  `TauCeti.MarkovBraid.homflyZSlice_reducedHomfly_toBraid_eq_zero_of_gt`: Morton's upper $z$-degree
  bound $\deg_z P_R(n, \beta(w)) \le \ell(w) - n$ for closed braid words.
- `TauCeti.KnotTheory.homflyZSlice_ringHomflyUnknot_pow`,
  `TauCeti.MarkovBraid.homflyZSlice_neg_nat_ringReducedHomfly_one_ne_zero`,
  `TauCeti.MarkovBraid.not_T_one_sub_T_neg_one_pow_succ_dvd_homflyZSlice_intReducedHomfly_one`,
  `TauCeti.MarkovBraid.homflyZSlice_two_intReducedHomfly_trefoil_ne_zero`: exact unknot-power
  slices and sharpness witnesses.
-/

public noncomputable section

open scoped LaurentPolynomial MonoidAlgebra Polynomial

namespace TauCeti

/-! ### 1. Writhe-twisted Hecke–HOMFLY evaluation and $z$-degree filtrations -/

section HeckeLiftAndFiltrations

open BraidGroup KnotTheory LaurentPolynomial

private def heckeHomflyEval : ℤ[X] →+* ℤ[T;T⁻¹][T;T⁻¹] :=
  C.comp (Polynomial.eval₂RingHom C (T 1))

private theorem heckeHomflyEval_X : heckeHomflyEval Polynomial.X = C (T 1) := by
  simp [heckeHomflyEval]

private theorem heckeHomflyEval_X_pow (d : ℕ) :
    heckeHomflyEval (Polynomial.X ^ d) = C (T (d : ℤ)) := by
  rw [map_pow, heckeHomflyEval_X, ← map_pow, T_pow, mul_one]

private theorem heckeHomflyEval_C (m : ℤ) :
    heckeHomflyEval (Polynomial.C m) = (m : ℤ[T;T⁻¹][T;T⁻¹]) := by simp [heckeHomflyEval]

private def heckeHomflyLift (n : ℕ) : (ℤ[X])[BraidGroup (n + 1)] →+ ℤ[T;T⁻¹][T;T⁻¹] :=
  MonoidAlgebra.liftNC heckeHomflyEval.toAddMonoidHom
    fun g : BraidGroup (n + 1) ↦
      T (PaperLib.BraidGroup.writhe g) * MarkovBraid.intReducedHomfly ⟨n, g⟩

private theorem heckeHomflyLift_single (n : ℕ) (g : BraidGroup (n + 1)) (p : ℤ[X]) :
    heckeHomflyLift n (MonoidAlgebra.single g p) =
      heckeHomflyEval p * (T (PaperLib.BraidGroup.writhe g) * MarkovBraid.intReducedHomfly ⟨n,
        g⟩) := by
  simp [heckeHomflyLift, MonoidAlgebra.liftNC_single]

private theorem heckeHomflyLift_single_one (n : ℕ) (g : BraidGroup (n + 1)) :
    heckeHomflyLift n (MonoidAlgebra.single g 1) =
      T (PaperLib.BraidGroup.writhe g) * MarkovBraid.intReducedHomfly ⟨n, g⟩ := by
  rw [heckeHomflyLift_single, map_one, one_mul]

private theorem heckeHomflyLift_smul (n : ℕ) (p : ℤ[X]) (x : (ℤ[X])[BraidGroup (n + 1)]) :
    heckeHomflyLift n (p • x) = heckeHomflyEval p * heckeHomflyLift n x := by
  induction x using MonoidAlgebra.induction_on generalizing p with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', heckeHomflyLift_single,
      heckeHomflyLift_single, map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  | smul s x hx => rw [smul_smul, hx, hx, map_mul, mul_assoc]

private theorem heckeHomflyLift_heckeRelator {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    heckeHomflyLift n (heckeRelator (ℤ[X]) Polynomial.X b c i) = 0 := by
  rw [heckeRelator_def, map_sub, map_sub, heckeHomflyLift_single_one, heckeHomflyLift_single_one,
    heckeHomflyLift_single, heckeHomflyEval_X]
  have hwp : PaperLib.BraidGroup.writhe (b * sigma (n := n + 1) i * c) =
      PaperLib.BraidGroup.writhe (b * c) + 1 := by
    simp only [PaperLib.BraidGroup.writhe_mul, PaperLib.BraidGroup.writhe_sigma]; ring
  have hwn : PaperLib.BraidGroup.writhe (b * (sigma (n := n + 1) i)⁻¹ * c) =
      PaperLib.BraidGroup.writhe (b * c) + (-1) := by
    simp only [PaperLib.BraidGroup.writhe_mul, PaperLib.BraidGroup.writhe_inv,
      PaperLib.BraidGroup.writhe_sigma]; ring
  rw [hwp, hwn, T_add, T_add]
  linear_combination
    T (PaperLib.BraidGroup.writhe (b * c)) * MarkovBraid.intReducedHomfly_skein b c i

private def heckeHomflyKer (n : ℕ) : Submodule (ℤ[X]) ((ℤ[X])[BraidGroup (n + 1)]) where
  carrier := {x | heckeHomflyLift n x = 0}
  zero_mem' := map_zero _
  add_mem' hx hy := by change heckeHomflyLift n _ = 0; rw [map_add, hx, hy, add_zero]
  smul_mem' p x hx := by
    change heckeHomflyLift n _ = 0; rw [heckeHomflyLift_smul, hx, mul_zero]

private theorem heckeHomflyLift_eq_zero_of_mem_heckeSkein {n : ℕ}
    {x : (ℤ[X])[BraidGroup (n + 1)]}
    (hx : x ∈ heckeSkein (ℤ[X]) Polynomial.X (n + 1)) : heckeHomflyLift n x = 0 :=
  ((heckeSkein_le_iff (ℤ[X]) Polynomial.X (p := heckeHomflyKer n)).mpr fun b c i ↦
    heckeHomflyLift_heckeRelator b c i) hx

private theorem heckeHomflyLift_strandIncl {n : ℕ} (d : BraidGroup (n + 1)) :
    heckeHomflyLift (n + 1) (MonoidAlgebra.single (strandIncl d) 1) =
      intHomflyUnknot * heckeHomflyLift n (MonoidAlgebra.single d 1) := by
  rw [heckeHomflyLift_single_one, heckeHomflyLift_single_one,
    PaperLib.BraidGroup.writhe_strandIncl, MarkovBraid.intReducedHomfly_strandIncl, mul_left_comm]

private theorem heckeHomflyLift_strandIncl_mul_sigma_last_mul_strandIncl {n : ℕ}
    (d e : BraidGroup (n + 1)) :
    heckeHomflyLift (n + 1)
        (MonoidAlgebra.single (strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e) 1) =
      T 1 * heckeHomflyLift n (MonoidAlgebra.single (e * d) 1) := by
  have hmeq : MarkovEquiv
      ⟨n + 1, strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e⟩ ⟨n, e * d⟩ := by
    simpa using
      PaperLib.MarkovBraid.markovEquiv_strandIncl_mul_sigma_last_zpow_mul_strandIncl d e 1
  have hw : PaperLib.BraidGroup.writhe
      (strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e) =
      1 + PaperLib.BraidGroup.writhe (e * d) := by
    simp only [PaperLib.BraidGroup.writhe_mul, PaperLib.BraidGroup.writhe_strandIncl,
      PaperLib.BraidGroup.writhe_sigma]; ring
  rw [heckeHomflyLift_single_one, heckeHomflyLift_single_one, hmeq.intReducedHomfly_eq, hw, T_add,
    mul_assoc]

private def poleFiltration (m : ℕ) : Submodule ℤ (ℤ[T;T⁻¹][T;T⁻¹]) where
  carrier := {Q | (∀ k : ℤ, k < -(m : ℤ) → homflyZSlice ℤ k Q = 0) ∧
    (∀ r : ℕ, r ≤ m → ((T 1 - T (-1) : ℤ[T;T⁻¹]) ^ r) ∣ homflyZSlice ℤ (-(r : ℤ)) Q)}
  zero_mem' := ⟨fun _ _ ↦ map_zero _, fun _ _ ↦ by rw [map_zero]; exact dvd_zero _⟩
  add_mem' hP hQ := ⟨fun k hk ↦ by rw [map_add, hP.1 k hk, hQ.1 k hk, add_zero],
    fun r hr ↦ by rw [map_add]; exact dvd_add (hP.2 r hr) (hQ.2 r hr)⟩
  smul_mem' c _ hQ := ⟨fun k hk ↦ by rw [map_zsmul, hQ.1 k hk, zsmul_zero],
    fun r hr ↦ by
      rcases hQ.2 r hr with ⟨d, hd⟩; exact ⟨c • d, by rw [map_zsmul, hd, mul_smul_comm]⟩⟩

private theorem poleFiltration_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    poleFiltration m₁ ≤ poleFiltration m₂ := fun Q hQ ↦
  ⟨fun k hk ↦ hQ.1 k (by omega), fun r hr ↦ by
    rcases le_or_gt r m₁ with hr₁ | hr₁
    · exact hQ.2 r hr₁
    · rw [hQ.1 (-(r : ℤ)) (by omega)]; exact dvd_zero _⟩

private theorem one_mem_poleFiltration_zero : (1 : ℤ[T;T⁻¹][T;T⁻¹]) ∈ poleFiltration 0 :=
  ⟨fun k hk ↦ by rw [homflyZSlice_one, ite_eq_right (by omega)],
   fun r hr ↦ by rw [Nat.le_zero.mp hr, pow_zero]; exact one_dvd _⟩

private theorem T_mul_mem_poleFiltration {m : ℕ} (s : ℤ) {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ poleFiltration m) : T s * Q ∈ poleFiltration m :=
  ⟨fun k hk ↦ by rw [homflyZSlice_T_mul, hQ.1 k hk, mul_zero],
   fun r hr ↦ by rw [homflyZSlice_T_mul]; exact dvd_mul_of_dvd_right (hQ.2 r hr) (T s)⟩

private theorem C_T_natCast_mul_mem_poleFiltration {m : ℕ} (d : ℕ) {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ poleFiltration m) : C (T (d : ℤ)) * Q ∈ poleFiltration (m - d) := by
  refine ⟨fun k hk ↦ by rw [homflyZSlice_C_T_mul]; exact hQ.1 (k - (d : ℤ)) (by omega),
    fun r hr ↦ ?_⟩
  rw [homflyZSlice_C_T_mul]
  rcases Nat.eq_zero_or_pos (m - d) with h0 | hpos
  · rw [Nat.le_zero.mp (hr.trans_eq h0), pow_zero]; exact one_dvd _
  · have hidx : -(r : ℤ) - (d : ℤ) = -((r + d : ℕ) : ℤ) := by push_cast; ring
    rw [hidx]; exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right r d)) (hQ.2 (r + d) (by omega))

private theorem heckeHomflyEval_mul_mem_poleFiltration {m : ℕ} (p : ℤ[X]) {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ poleFiltration m) : heckeHomflyEval p * Q ∈ poleFiltration m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul]; exact add_mem hp hq
  | monomial d a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, heckeHomflyEval_C, heckeHomflyEval_X_pow,
      mul_assoc, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ a
      (poleFiltration_mono (Nat.sub_le m d) (C_T_natCast_mul_mem_poleFiltration d hQ))

private theorem intHomflyUnknot_mul_mem_poleFiltration {m : ℕ} {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ poleFiltration m) : intHomflyUnknot * Q ∈ poleFiltration (m + 1) := by
  rw [intHomflyUnknot_def]
  refine ⟨fun k hk ↦ by
      rw [homflyZSlice_ringHomflyUnknot_mul, hQ.1 (k + 1) (by omega), mul_zero],
    fun r hr ↦ ?_⟩
  cases r with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ r =>
    have hidx : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
    rw [homflyZSlice_ringHomflyUnknot_mul, hidx, pow_succ']
    exact mul_dvd_mul_left (T 1 - T (-1)) (hQ.2 r (by omega))

private def heckePolePullback (n m : ℕ) : Submodule (ℤ[X]) ((ℤ[X])[BraidGroup (n + 1)]) where
  carrier := {x | heckeHomflyLift n x ∈ poleFiltration m}
  zero_mem' := by change heckeHomflyLift n 0 ∈ poleFiltration m; rw [map_zero]; exact zero_mem _
  add_mem' hx hy := by
    change heckeHomflyLift n _ ∈ poleFiltration m; rw [map_add]; exact add_mem hx hy
  smul_mem' p x hx := by
    change heckeHomflyLift n (p • x) ∈ poleFiltration m
    rw [heckeHomflyLift_smul]; exact heckeHomflyEval_mul_mem_poleFiltration p hx

private theorem heckeHomflyLift_single_mem_poleFiltration_of_ofPerm {n : ℕ}
    (hI : ∀ w : Equiv.Perm (Fin (n + 1)),
      heckeHomflyLift n (MonoidAlgebra.single (ofPerm w) 1) ∈ poleFiltration (orbitCount w - 1))
    (b : BraidGroup (n + 1)) :
    heckeHomflyLift n (MonoidAlgebra.single b 1) ∈
      poleFiltration (MarkovBraid.componentCount ⟨n, b⟩ - 1) := by
  rw [MarkovBraid.componentCount_eq_orbitCount]
  set π := permHom (n + 1) b
  have hle : reflectionFiltration π ⊔ heckeSkein (ℤ[X]) Polynomial.X (n + 1) ≤
      heckePolePullback n (orbitCount π - 1) := by
    refine sup_le (reflectionFiltration_le_iff.mpr fun w ↦ ?_) fun x hx ↦ ?_
    · change heckeHomflyLift n _ ∈ poleFiltration (orbitCount π - 1)
      rw [heckeHomflyLift_smul, heckeHomflyEval_X_pow]
      have horb := orbitCount_le_orbitCount_add_permReflectionDist w π
      exact poleFiltration_mono (by omega)
        (C_T_natCast_mul_mem_poleFiltration (permReflectionDist w π) (hI w))
    · change heckeHomflyLift n x ∈ poleFiltration (orbitCount π - 1)
      rw [heckeHomflyLift_eq_zero_of_mem_heckeSkein hx]; exact zero_mem _
  exact hle (single_mem_reflectionFiltration_sup_heckeSkein b)

private theorem heckeHomflyLift_single_ofPerm_mem_poleFiltration :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin (n + 1))),
      heckeHomflyLift n (MonoidAlgebra.single (ofPerm w) 1) ∈ poleFiltration (orbitCount w - 1)
  | 0, w => by
    have hw1 : w = 1 := Equiv.ext fun _ ↦ Fin.ext (by omega)
    rw [hw1, ofPerm_one, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin,
      heckeHomflyLift_single_one, PaperLib.BraidGroup.writhe_one, T_zero, one_mul,
      MarkovBraid.intReducedHomfly_one, pow_zero]
    exact one_mem_poleFiltration_zero
  | n + 1, w => by
    have hII := heckeHomflyLift_single_mem_poleFiltration_of_ofPerm
      (heckeHomflyLift_single_ofPerm_mem_poleFiltration n)
    rcases ofPerm_coset_factorization w with ⟨-, u, hof, -, horb⟩ | ⟨-, u, v, hof, -, horb⟩
    · have hpos : 0 < orbitCount u := Equiv.Perm.orbitCount_pos u
      have hsub : orbitCount w - 1 = (orbitCount u - 1) + 1 := by omega
      rw [hof, heckeHomflyLift_strandIncl, hsub]
      exact intHomflyUnknot_mul_mem_poleFiltration
        (heckeHomflyLift_single_ofPerm_mem_poleFiltration n u)
    · rw [hof, heckeHomflyLift_strandIncl_mul_sigma_last_mul_strandIncl, horb]
      exact T_mul_mem_poleFiltration 1 (hII (ofPerm v * ofPerm u))

private theorem intReducedHomfly_mem_poleFiltration (β : MarkovBraid) :
    β.intReducedHomfly ∈ poleFiltration (β.componentCount - 1) := by
  rcases β with ⟨n, b⟩
  have hb := heckeHomflyLift_single_mem_poleFiltration_of_ofPerm
    (heckeHomflyLift_single_ofPerm_mem_poleFiltration n) b
  rw [heckeHomflyLift_single_one] at hb
  have hmul := T_mul_mem_poleFiltration (-PaperLib.BraidGroup.writhe b) hb
  rwa [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul] at hmul

private def zUpperFiltration (d : ℤ) : Submodule ℤ (ℤ[T;T⁻¹][T;T⁻¹]) where
  carrier := {Q | ∀ k : ℤ, d < k → homflyZSlice ℤ k Q = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hP hQ k hk := by rw [map_add, hP k hk, hQ k hk, add_zero]
  smul_mem' c _ hQ k hk := by rw [map_zsmul, hQ k hk, zsmul_zero]

private theorem zUpperFiltration_mono {d₁ d₂ : ℤ} (h : d₁ ≤ d₂) :
    zUpperFiltration d₁ ≤ zUpperFiltration d₂ := fun _ hQ k hk ↦ hQ k (lt_of_le_of_lt h hk)

private theorem one_mem_zUpperFiltration_zero : (1 : ℤ[T;T⁻¹][T;T⁻¹]) ∈ zUpperFiltration 0 :=
  fun k hk ↦ by rw [homflyZSlice_one, ite_eq_right (by omega)]

private theorem T_mul_mem_zUpperFiltration {d : ℤ} (s : ℤ) {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ zUpperFiltration d) : T s * Q ∈ zUpperFiltration d :=
  fun k hk ↦ by rw [homflyZSlice_T_mul, hQ k hk, mul_zero]

private theorem C_T_natCast_mul_mem_zUpperFiltration {d : ℤ} (p : ℕ) {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ zUpperFiltration d) : C (T (p : ℤ)) * Q ∈ zUpperFiltration (d + (p : ℤ)) :=
  fun k hk ↦ by rw [homflyZSlice_C_T_mul]; exact hQ (k - (p : ℤ)) (by omega)

private theorem intHomflyUnknot_mul_mem_zUpperFiltration {d : ℤ} {Q : ℤ[T;T⁻¹][T;T⁻¹]}
    (hQ : Q ∈ zUpperFiltration d) : intHomflyUnknot * Q ∈ zUpperFiltration (d - 1) :=
  fun k hk ↦ by
    rw [intHomflyUnknot_def, homflyZSlice_ringHomflyUnknot_mul, hQ (k + 1) (by omega), mul_zero]

private theorem wordLengthFiltration_sup_heckeSkein_le_zUpperFiltration {n : ℕ}
    (hPerm : ∀ w : Equiv.Perm (Fin (n + 1)),
      heckeHomflyLift n (MonoidAlgebra.single (ofPerm w) 1) ∈
        zUpperFiltration (((permCoxeterSystem (n + 1)).length w : ℤ) - (n : ℤ)))
    (L : ℕ) :
    wordLengthFiltration n L ⊔ (heckeSkein (ℤ[X]) Polynomial.X (n + 1)).restrictScalars ℤ ≤
      (zUpperFiltration ((L : ℤ) - (n : ℤ))).comap (heckeHomflyLift n).toIntLinearMap := by
  refine sup_le (wordLengthFiltration_le_iff.mpr fun w p hle ↦ ?_) fun x hx ↦ ?_
  · rw [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap, heckeHomflyLift_single,
      heckeHomflyEval_X_pow, ← heckeHomflyLift_single_one]
    exact zUpperFiltration_mono (by omega)
      (C_T_natCast_mul_mem_zUpperFiltration p (hPerm w))
  · rw [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap,
      heckeHomflyLift_eq_zero_of_mem_heckeSkein hx]
    exact zero_mem _

private theorem heckeHomflyLift_single_ofPerm_mem_zUpperFiltration :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin (n + 1))),
      heckeHomflyLift n (MonoidAlgebra.single (ofPerm w) 1) ∈
        zUpperFiltration (((permCoxeterSystem (n + 1)).length w : ℤ) - (n : ℤ))
  | 0, w => by
    have hw1 : w = 1 := Equiv.ext fun _ ↦ Fin.ext (by omega)
    rw [hw1, ofPerm_one, CoxeterSystem.length_one, Nat.cast_zero, sub_self,
      heckeHomflyLift_single_one, PaperLib.BraidGroup.writhe_one, T_zero, one_mul,
      MarkovBraid.intReducedHomfly_one, pow_zero]
    exact one_mem_zUpperFiltration_zero
  | n + 1, w => by
    have hW := wordLengthFiltration_sup_heckeSkein_le_zUpperFiltration
      (heckeHomflyLift_single_ofPerm_mem_zUpperFiltration n)
    rcases ofPerm_coset_factorization w with ⟨-, u, hof, hlen, -⟩ | ⟨-, u, v, hof, hlen, -⟩
    · have hdeg : (((permCoxeterSystem (n + 1)).length u : ℤ) - (n : ℤ)) - 1 =
          ((permCoxeterSystem (n + 2)).length w : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
      rw [hof, heckeHomflyLift_strandIncl, ← hdeg]
      exact intHomflyUnknot_mul_mem_zUpperFiltration
        (heckeHomflyLift_single_ofPerm_mem_zUpperFiltration n u)
    · have hvu : heckeHomflyLift n (MonoidAlgebra.single (ofPerm v * ofPerm u) 1) ∈
          zUpperFiltration
            ((((permCoxeterSystem (n + 1)).length v +
              (permCoxeterSystem (n + 1)).length u : ℕ) : ℤ) - (n : ℤ)) :=
        hW _ (single_ofPerm_mul_ofPerm_mem_wordLengthFiltration_sup_heckeSkein v u)
      have hdeg :
          (((permCoxeterSystem (n + 1)).length v +
              (permCoxeterSystem (n + 1)).length u : ℕ) : ℤ) - (n : ℤ) =
            ((permCoxeterSystem (n + 2)).length w : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
      rw [hof, heckeHomflyLift_strandIncl_mul_sigma_last_mul_strandIncl, ← hdeg]
      exact T_mul_mem_zUpperFiltration 1 hvu

private theorem intReducedHomfly_toBraid_mem_zUpperFiltration {n : ℕ} (w : BraidWord (n + 1)) :
    MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩ ∈ zUpperFiltration ((w.length : ℤ) - (n : ℤ)) := by
  have hw : heckeHomflyLift n (MonoidAlgebra.single w.toBraid 1) ∈
      zUpperFiltration ((w.length : ℤ) - (n : ℤ)) :=
    wordLengthFiltration_sup_heckeSkein_le_zUpperFiltration
      (heckeHomflyLift_single_ofPerm_mem_zUpperFiltration n) w.length
      (BraidWord.single_toBraid_mem_wordLengthFiltration_sup_heckeSkein w)
  rw [heckeHomflyLift_single_one] at hw
  have hmul := T_mul_mem_zUpperFiltration (-PaperLib.BraidGroup.writhe w.toBraid) hw
  rwa [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul] at hmul

end HeckeLiftAndFiltrations

/-! ### 2. Lickorish–Millett pole bound, $(a - a^{-1})^r$ divisibility, and knot $z^2$-structure -/

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial

/-- **Lickorish–Millett minimum $z$-exponent bound over `ℤ`**: for every Markov braid `β` and
every integer $k < 1 - c(\beta)$, the $z^k$-slice of `β.intReducedHomfly` vanishes in
$\mathbb{Z}[a, a^{-1}]$. -/
theorem homflyZSlice_intReducedHomfly_eq_zero_of_lt (β : MarkovBraid) {k : ℤ}
    (hk : k < 1 - (β.componentCount : ℤ)) :
    homflyZSlice ℤ k β.intReducedHomfly = 0 := by
  have hpos := β.componentCount_pos
  exact (intReducedHomfly_mem_poleFiltration β).1 k (by omega)

/-- Scalar coefficient form of the Lickorish–Millett minimum $z$-exponent bound over `ℤ`. -/
theorem coeff_intReducedHomfly_eq_zero_of_lt_z (β : MarkovBraid) (j : ℤ) {k : ℤ}
    (hk : k < 1 - (β.componentCount : ℤ)) :
    (β.intReducedHomfly.coeff j).coeff k = 0 := by
  simpa only [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff j) (homflyZSlice_intReducedHomfly_eq_zero_of_lt β hk)

/-- **Lickorish–Millett minimum $z$-exponent bound over any commutative ring `R`**: for every
Markov braid `β` and every integer $k < 1 - c(\beta)$, the $z^k$-slice of `β.ringReducedHomfly R`
vanishes in $R[a, a^{-1}]$. -/
theorem homflyZSlice_ringReducedHomfly_eq_zero_of_lt (R : Type*) [CommRing R] (β : MarkovBraid)
    {k : ℤ} (hk : k < 1 - (β.componentCount : ℤ)) :
    homflyZSlice R k (β.ringReducedHomfly R) = 0 := by
  rw [ringReducedHomfly_def, ← mapRingHom_homflyZSlice,
    homflyZSlice_intReducedHomfly_eq_zero_of_lt β hk, map_zero]

/-- Scalar coefficient form of the Lickorish–Millett minimum $z$-exponent bound over any
commutative ring `R`: $[a^j z^k] P_R(\beta) = 0$ whenever $k < 1 - c(\beta)$. -/
theorem coeff_coeff_ringReducedHomfly_eq_zero_of_lt_z (R : Type*) [CommRing R] (β : MarkovBraid)
    (j : ℤ) {k : ℤ} (hk : k < 1 - (β.componentCount : ℤ)) :
    ((β.ringReducedHomfly R).coeff j).coeff k = 0 := by
  simpa only [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) (homflyZSlice_ringReducedHomfly_eq_zero_of_lt R β hk)

/-- **Lickorish–Millett minimum $z$-exponent bound over any field `K`**. -/
theorem homflyZSlice_reducedHomfly_eq_zero_of_lt (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : k < 1 - (β.componentCount : ℤ)) :
    homflyZSlice K k (β.reducedHomfly K) = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact homflyZSlice_ringReducedHomfly_eq_zero_of_lt K β hk

/-- Scalar coefficient form of the Lickorish–Millett minimum $z$-exponent bound over any field
`K`. -/
theorem coeff_coeff_reducedHomfly_eq_zero_of_lt_z (K : Type*) [Field K] (β : MarkovBraid) (j : ℤ)
    {k : ℤ} (hk : k < 1 - (β.componentCount : ℤ)) :
    ((β.reducedHomfly K).coeff j).coeff k = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact coeff_coeff_ringReducedHomfly_eq_zero_of_lt_z K β j hk

/-- Every $z$-exponent in `homflyZSupport (β.ringReducedHomfly R)` is at least $1 - c(\beta)$. -/
theorem one_sub_componentCount_le_of_mem_homflyZSupport_ringReducedHomfly {R : Type*} [CommRing R]
    {β : MarkovBraid} {k : ℤ} (hk : k ∈ homflyZSupport (β.ringReducedHomfly R)) :
    1 - (β.componentCount : ℤ) ≤ k := by
  by_contra hlt
  exact (mem_homflyZSupport_iff.mp hk)
    (homflyZSlice_ringReducedHomfly_eq_zero_of_lt R β (not_le.mp hlt))

/-- Minimum $z$-exponent bound for the unreduced integral HOMFLY-PT polynomial: all $z^k$-slices
of `β.intHomfly` vanish for $k < -c(\beta)$. -/
theorem homflyZSlice_intHomfly_eq_zero_of_lt (β : MarkovBraid) {k : ℤ}
    (hk : k < -(β.componentCount : ℤ)) :
    homflyZSlice ℤ k β.intHomfly = 0 := by
  rw [intHomfly_def, intHomflyUnknot_def, homflyZSlice_ringHomflyUnknot_mul,
    homflyZSlice_intReducedHomfly_eq_zero_of_lt β (by omega), mul_zero]

/-- Minimum $z$-exponent bound for the unreduced HOMFLY-PT polynomial over any commutative ring
`R`: all $z^k$-slices of `β.ringHomfly R` vanish for $k < -c(\beta)$. -/
theorem homflyZSlice_ringHomfly_eq_zero_of_lt (R : Type*) [CommRing R] (β : MarkovBraid) {k : ℤ}
    (hk : k < -(β.componentCount : ℤ)) :
    homflyZSlice R k (β.ringHomfly R) = 0 := by
  rw [ringHomfly_def, ← mapRingHom_homflyZSlice, homflyZSlice_intHomfly_eq_zero_of_lt β hk,
    map_zero]

/-- Minimum $z$-exponent bound for the unreduced HOMFLY-PT polynomial over any field `K`. -/
theorem homflyZSlice_homfly_eq_zero_of_lt (K : Type*) [Field K] (β : MarkovBraid) {k : ℤ}
    (hk : k < -(β.componentCount : ℤ)) :
    homflyZSlice K k (β.homfly K) = 0 := by
  rw [← ringHomfly_eq_homfly]; exact homflyZSlice_ringHomfly_eq_zero_of_lt K β hk

/-- **Lickorish–Millett quantum-dimension divisibility over `ℤ`**: for every Markov braid `β` and
every $r \le c(\beta) - 1$, $(a - a^{-1})^r$ divides the $z^{-r}$-slice of `β.intReducedHomfly` in
$\mathbb{Z}[a, a^{-1}]$. -/
theorem T_one_sub_T_neg_one_pow_dvd_homflyZSlice_intReducedHomfly (β : MarkovBraid) {r : ℕ}
    (hr : r ≤ β.componentCount - 1) :
    ((T 1 - T (-1) : ℤ[T;T⁻¹]) ^ r) ∣ homflyZSlice ℤ (-(r : ℤ)) β.intReducedHomfly :=
  (intReducedHomfly_mem_poleFiltration β).2 r hr

/-- **Lickorish–Millett quantum-dimension divisibility over any commutative ring `R`**: for every
Markov braid `β` and every $r \le c(\beta) - 1$, $(a - a^{-1})^r$ divides the $z^{-r}$-slice of
`β.ringReducedHomfly R` in $R[a, a^{-1}]$. -/
theorem T_one_sub_T_neg_one_pow_dvd_homflyZSlice_ringReducedHomfly (R : Type*) [CommRing R]
    (β : MarkovBraid) {r : ℕ} (hr : r ≤ β.componentCount - 1) :
    ((T 1 - T (-1) : R[T;T⁻¹]) ^ r) ∣ homflyZSlice R (-(r : ℤ)) (β.ringReducedHomfly R) := by
  have hZ : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R) (T 1 - T (-1) : ℤ[T;T⁻¹]) =
      (T 1 - T (-1) : R[T;T⁻¹]) := by
    simp only [map_sub, T, AddMonoidAlgebra.mapRingHom_single, map_one]
  have hdvd := map_dvd (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R))
    (T_one_sub_T_neg_one_pow_dvd_homflyZSlice_intReducedHomfly β hr)
  rwa [map_pow, hZ, mapRingHom_homflyZSlice, ← ringReducedHomfly_def] at hdvd

/-- **Lickorish–Millett quantum-dimension divisibility over any field `K`**. -/
theorem T_one_sub_T_neg_one_pow_dvd_homflyZSlice_reducedHomfly (K : Type*) [Field K]
    (β : MarkovBraid) {r : ℕ} (hr : r ≤ β.componentCount - 1) :
    ((T 1 - T (-1) : K[T;T⁻¹]) ^ r) ∣ homflyZSlice K (-(r : ℤ)) (β.reducedHomfly K) := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact T_one_sub_T_neg_one_pow_dvd_homflyZSlice_ringReducedHomfly K β hr

/-- Combining quantum-dimension divisibility for $r \le c(\beta) - 1$ with vanishing below
$1 - c(\beta)$, $(a - a^{-1})^r$ divides the $z^{-r}$-slice of `β.intReducedHomfly` for **every**
natural number `r`. -/
theorem T_one_sub_T_neg_one_pow_dvd_homflyZSlice_neg_nat_intReducedHomfly (β : MarkovBraid)
    (r : ℕ) :
    ((T 1 - T (-1) : ℤ[T;T⁻¹]) ^ r) ∣ homflyZSlice ℤ (-(r : ℤ)) β.intReducedHomfly := by
  rcases le_or_gt r (β.componentCount - 1) with hr | hr
  · exact T_one_sub_T_neg_one_pow_dvd_homflyZSlice_intReducedHomfly β hr
  · have hpos := β.componentCount_pos
    rw [homflyZSlice_intReducedHomfly_eq_zero_of_lt β (by omega)]; exact dvd_zero _

/-- Unconditional $(a - a^{-1})^r$ divisibility of the $z^{-r}$-slice of `β.ringReducedHomfly R`
for every `r : ℕ` and every commutative ring `R`. -/
theorem T_one_sub_T_neg_one_pow_dvd_homflyZSlice_neg_nat_ringReducedHomfly (R : Type*) [CommRing R]
    (β : MarkovBraid) (r : ℕ) :
    ((T 1 - T (-1) : R[T;T⁻¹]) ^ r) ∣ homflyZSlice R (-(r : ℤ)) (β.ringReducedHomfly R) := by
  have hZ : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R) (T 1 - T (-1) : ℤ[T;T⁻¹]) =
      (T 1 - T (-1) : R[T;T⁻¹]) := by
    simp only [map_sub, T, AddMonoidAlgebra.mapRingHom_single, map_one]
  have hdvd := map_dvd (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R))
    (T_one_sub_T_neg_one_pow_dvd_homflyZSlice_neg_nat_intReducedHomfly β r)
  rwa [map_pow, hZ, mapRingHom_homflyZSlice, ← ringReducedHomfly_def] at hdvd

/-- Every negative-$z$ slice ($k < 0$) of `β.intReducedHomfly` is divisible by $a - a^{-1}$ in
$\mathbb{Z}[a, a^{-1}]$. -/
theorem T_one_sub_T_neg_one_dvd_homflyZSlice_intReducedHomfly_of_neg (β : MarkovBraid) {k : ℤ}
    (hk : k < 0) :
    (T 1 - T (-1) : ℤ[T;T⁻¹]) ∣ homflyZSlice ℤ k β.intReducedHomfly := by
  have hk_eq : k = -((-k).toNat : ℤ) := by omega
  have hr_pos : 1 ≤ (-k).toNat := by omega
  rw [hk_eq, ← pow_one (T 1 - T (-1) : ℤ[T;T⁻¹])]
  exact dvd_trans (pow_dvd_pow _ hr_pos)
    (T_one_sub_T_neg_one_pow_dvd_homflyZSlice_neg_nat_intReducedHomfly β (-k).toNat)

/-- Every negative-$z$ slice ($k < 0$) of `β.ringReducedHomfly R` is divisible by $a - a^{-1}$ in
$R[a, a^{-1}]$ over any commutative ring `R`. -/
theorem T_one_sub_T_neg_one_dvd_homflyZSlice_ringReducedHomfly_of_neg (R : Type*) [CommRing R]
    (β : MarkovBraid) {k : ℤ} (hk : k < 0) :
    (T 1 - T (-1) : R[T;T⁻¹]) ∣ homflyZSlice R k (β.ringReducedHomfly R) := by
  have hZ : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R) (T 1 - T (-1) : ℤ[T;T⁻¹]) =
      (T 1 - T (-1) : R[T;T⁻¹]) := by
    simp only [map_sub, T, AddMonoidAlgebra.mapRingHom_single, map_one]
  have hdvd := map_dvd (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R))
    (T_one_sub_T_neg_one_dvd_homflyZSlice_intReducedHomfly_of_neg β hk)
  rwa [hZ, mapRingHom_homflyZSlice, ← ringReducedHomfly_def] at hdvd

/-- Every negative-$z$ slice ($k < 0$) of `β.reducedHomfly K` is divisible by $a - a^{-1}$ in
$K[a, a^{-1}]$ over any field `K`. -/
theorem T_one_sub_T_neg_one_dvd_homflyZSlice_reducedHomfly_of_neg (K : Type*) [Field K]
    (β : MarkovBraid) {k : ℤ} (hk : k < 0) :
    (T 1 - T (-1) : K[T;T⁻¹]) ∣ homflyZSlice K k (β.reducedHomfly K) := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact T_one_sub_T_neg_one_dvd_homflyZSlice_ringReducedHomfly_of_neg K β hk

/-- For a knot presentation (`β.IsKnot`), every negative-$z$ slice of `β.intReducedHomfly`
vanishes in $\mathbb{Z}[a, a^{-1}]$. -/
theorem IsKnot.homflyZSlice_intReducedHomfly_eq_zero_of_neg {β : MarkovBraid} (hβ : β.IsKnot)
    {k : ℤ} (hk : k < 0) :
    homflyZSlice ℤ k β.intReducedHomfly = 0 := by
  refine homflyZSlice_intReducedHomfly_eq_zero_of_lt β ?_
  rwa [(isKnot_iff β).mp hβ, Nat.cast_one, sub_self]

/-- For a knot presentation (`β.IsKnot`), every negative-$z$ slice of `β.ringReducedHomfly R`
vanishes over any commutative ring `R`. -/
theorem IsKnot.homflyZSlice_ringReducedHomfly_eq_zero_of_neg {β : MarkovBraid} (hβ : β.IsKnot)
    (R : Type*) [CommRing R] {k : ℤ} (hk : k < 0) :
    homflyZSlice R k (β.ringReducedHomfly R) = 0 := by
  refine homflyZSlice_ringReducedHomfly_eq_zero_of_lt R β ?_
  rwa [(isKnot_iff β).mp hβ, Nat.cast_one, sub_self]

/-- For a knot presentation (`β.IsKnot`), every negative-$z$ slice of `β.reducedHomfly K` vanishes
over any field `K`. -/
theorem IsKnot.homflyZSlice_reducedHomfly_eq_zero_of_neg {β : MarkovBraid} (hβ : β.IsKnot)
    (K : Type*) [Field K] {k : ℤ} (hk : k < 0) :
    homflyZSlice K k (β.reducedHomfly K) = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact hβ.homflyZSlice_ringReducedHomfly_eq_zero_of_neg K hk

/-- For a knot presentation (`β.IsKnot`), $[a^j z^k] P_R(\beta) = 0$ for all $j \in \mathbb{Z}$ and
all $k < 0$ over any commutative ring `R`. -/
theorem IsKnot.coeff_coeff_ringReducedHomfly_eq_zero_of_neg_z {β : MarkovBraid} (hβ : β.IsKnot)
    (R : Type*) [CommRing R] (j : ℤ) {k : ℤ} (hk : k < 0) :
    ((β.ringReducedHomfly R).coeff j).coeff k = 0 := by
  simpa only [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j) (hβ.homflyZSlice_ringReducedHomfly_eq_zero_of_neg R hk)

/-- **Even-$z^2$ polynomial compression on knots over any commutative ring `R`**: for a knot
presentation (`β.IsKnot`), `β.ringReducedHomfly R` contains only non-negative even powers of $z$
and equals the evaluation of `homflyEvenZCompress R (β.ringReducedHomfly R)` at $X = z^2$. -/
theorem IsKnot.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_ringReducedHomfly {β : MarkovBraid}
    (hβ : β.IsKnot) (R : Type*) [CommRing R] :
    Polynomial.eval₂ (homflyIncludeA R) (C (T 2)) (homflyEvenZCompress R (β.ringReducedHomfly R)) =
      β.ringReducedHomfly R :=
  eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress
    (fun _ hk ↦ hβ.homflyZSlice_ringReducedHomfly_eq_zero_of_neg R hk)
    (fun _ hk ↦ hβ.homflyZSlice_ringReducedHomfly_odd R hk)

/-- **Even-$z^2$ polynomial compression on knots over `ℤ`**: for a knot presentation (`β.IsKnot`),
evaluating `homflyEvenZCompress ℤ β.intReducedHomfly` at $X = z^2$ recovers
`β.intReducedHomfly`. -/
theorem IsKnot.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_intReducedHomfly {β : MarkovBraid}
    (hβ : β.IsKnot) :
    Polynomial.eval₂ (homflyIncludeA ℤ) (C (T 2)) (homflyEvenZCompress ℤ β.intReducedHomfly) =
      β.intReducedHomfly := by
  simpa only [ringReducedHomfly_int] using
    hβ.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_ringReducedHomfly ℤ

/-- **Even-$z^2$ polynomial compression on knots over any field `K`**. -/
theorem IsKnot.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_reducedHomfly {β : MarkovBraid}
    (hβ : β.IsKnot) (K : Type*) [Field K] :
    Polynomial.eval₂ (homflyIncludeA K) (C (T 2)) (homflyEvenZCompress K (β.reducedHomfly K)) =
      β.reducedHomfly K := by
  simpa only [ringReducedHomfly_eq_reducedHomfly] using
    hβ.eval₂_homflyIncludeA_C_T_two_homflyEvenZCompress_ringReducedHomfly K

end MarkovBraid

namespace MarkovQuotient

open KnotTheory LaurentPolynomial PaperLib PaperLib.MarkovQuotient

/-- Lickorish–Millett minimum $z$-exponent bound descended to `MarkovQuotient`. -/
theorem homflyZSlice_ringReducedHomfly_eq_zero_of_lt (R : Type*) [CommRing R] (x : MarkovQuotient)
    {k : ℤ} (hk : k < 1 - (x.componentCount : ℤ)) :
    homflyZSlice R k (ringReducedHomfly R x) = 0 := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective x
  rw [ringReducedHomfly_toMarkovQuotient]
  exact MarkovBraid.homflyZSlice_ringReducedHomfly_eq_zero_of_lt R β
    (by simpa only [componentCount_toMarkovQuotient] using hk)

/-- Lickorish–Millett $(a - a^{-1})^r$ divisibility descended to `MarkovQuotient`. -/
theorem T_one_sub_T_neg_one_pow_dvd_homflyZSlice_ringReducedHomfly (R : Type*) [CommRing R]
    (x : MarkovQuotient) {r : ℕ} (hr : r ≤ x.componentCount - 1) :
    ((T 1 - T (-1) : R[T;T⁻¹]) ^ r) ∣ homflyZSlice R (-(r : ℤ)) (ringReducedHomfly R x) := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective x
  rw [ringReducedHomfly_toMarkovQuotient]
  exact MarkovBraid.T_one_sub_T_neg_one_pow_dvd_homflyZSlice_ringReducedHomfly R β
    (by simpa only [componentCount_toMarkovQuotient] using hr)

/-- Negative-$z$ divisibility by $a - a^{-1}$ descended to `MarkovQuotient`. -/
theorem T_one_sub_T_neg_one_dvd_homflyZSlice_ringReducedHomfly_of_neg (R : Type*) [CommRing R]
    (x : MarkovQuotient) {k : ℤ} (hk : k < 0) :
    (T 1 - T (-1) : R[T;T⁻¹]) ∣ homflyZSlice R k (ringReducedHomfly R x) := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective x
  rw [ringReducedHomfly_toMarkovQuotient]
  exact MarkovBraid.T_one_sub_T_neg_one_dvd_homflyZSlice_ringReducedHomfly_of_neg R β hk

end MarkovQuotient

/-! ### 3. Morton's upper $z$-degree bound for closed braid words -/

namespace MarkovBraid

open KnotTheory LaurentPolynomial

/-- **Morton's upper $z$-degree bound over `ℤ`**: for every braid word `w : BraidWord (n + 1)` on
`n + 1` strands and every integer $k > \ell(w) - n$, the $z^k$-slice of
`MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩` vanishes in $\mathbb{Z}[a, a^{-1}]$. -/
theorem homflyZSlice_intReducedHomfly_toBraid_eq_zero_of_gt {n : ℕ} (w : BraidWord (n + 1)) {k : ℤ}
    (hk : (w.length : ℤ) - n < k) :
    homflyZSlice ℤ k (MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩) = 0 :=
  intReducedHomfly_toBraid_mem_zUpperFiltration w k hk

/-- Scalar coefficient form of Morton's upper $z$-degree bound over `ℤ`. -/
theorem coeff_intReducedHomfly_toBraid_eq_zero_of_gt_z {n : ℕ} (w : BraidWord (n + 1)) (j : ℤ)
    {k : ℤ} (hk : (w.length : ℤ) - n < k) :
    ((MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩).coeff j).coeff k = 0 := by
  simpa only [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff j)
      (homflyZSlice_intReducedHomfly_toBraid_eq_zero_of_gt w hk)

/-- **Morton's upper $z$-degree bound over any commutative ring `R`**: for every braid word
`w : BraidWord (n + 1)` and every integer $k > \ell(w) - n$, the $z^k$-slice of
`MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩` vanishes in $R[a, a^{-1}]$. -/
theorem homflyZSlice_ringReducedHomfly_toBraid_eq_zero_of_gt (R : Type*) [CommRing R] {n : ℕ}
    (w : BraidWord (n + 1)) {k : ℤ} (hk : (w.length : ℤ) - n < k) :
    homflyZSlice R k (MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩) = 0 := by
  rw [ringReducedHomfly_def, ← mapRingHom_homflyZSlice,
    homflyZSlice_intReducedHomfly_toBraid_eq_zero_of_gt w hk, map_zero]

/-- Scalar coefficient form of Morton's upper $z$-degree bound over any commutative ring `R`:
$[a^j z^k] P_R(n, \beta(w)) = 0$ for all $j \in \mathbb{Z}$ whenever $k > \ell(w) - n$. -/
theorem coeff_coeff_ringReducedHomfly_toBraid_eq_zero_of_gt_z (R : Type*) [CommRing R] {n : ℕ}
    (w : BraidWord (n + 1)) (j : ℤ) {k : ℤ} (hk : (w.length : ℤ) - n < k) :
    ((MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩).coeff j).coeff k = 0 := by
  simpa only [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : R[T;T⁻¹] ↦ p.coeff j)
      (homflyZSlice_ringReducedHomfly_toBraid_eq_zero_of_gt R w hk)

/-- **Morton's upper $z$-degree bound over any field `K`**. -/
theorem homflyZSlice_reducedHomfly_toBraid_eq_zero_of_gt (K : Type*) [Field K] {n : ℕ}
    (w : BraidWord (n + 1)) {k : ℤ} (hk : (w.length : ℤ) - n < k) :
    homflyZSlice K k (MarkovBraid.reducedHomfly K ⟨n, w.toBraid⟩) = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact homflyZSlice_ringReducedHomfly_toBraid_eq_zero_of_gt K w hk

/-- Scalar coefficient form of Morton's upper $z$-degree bound over any field `K`. -/
theorem coeff_coeff_reducedHomfly_toBraid_eq_zero_of_gt_z (K : Type*) [Field K] {n : ℕ}
    (w : BraidWord (n + 1)) (j : ℤ) {k : ℤ} (hk : (w.length : ℤ) - n < k) :
    ((MarkovBraid.reducedHomfly K ⟨n, w.toBraid⟩).coeff j).coeff k = 0 := by
  rw [← ringReducedHomfly_eq_reducedHomfly]
  exact coeff_coeff_ringReducedHomfly_toBraid_eq_zero_of_gt_z K w j hk

/-- Every $z$-exponent in `homflyZSupport (MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩)` is at
most $\ell(w) - n$. -/
theorem le_length_sub_of_mem_homflyZSupport_ringReducedHomfly_toBraid {R : Type*} [CommRing R]
    {n : ℕ} {w : BraidWord (n + 1)} {k : ℤ}
    (hk : k ∈ homflyZSupport (MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩)) :
    k ≤ (w.length : ℤ) - n := by
  by_contra hgt
  exact (mem_homflyZSupport_iff.mp hk)
    (homflyZSlice_ringReducedHomfly_toBraid_eq_zero_of_gt R w (not_le.mp hgt))

/-- Unreduced Morton upper $z$-degree bound over any commutative ring `R`: all $z^k$-slices of
`MarkovBraid.ringHomfly R ⟨n, w.toBraid⟩` vanish for $k > \ell(w) - (n + 1)$. -/
theorem homflyZSlice_ringHomfly_toBraid_eq_zero_of_gt (R : Type*) [CommRing R] {n : ℕ}
    (w : BraidWord (n + 1)) {k : ℤ} (hk : (w.length : ℤ) - ((n + 1 : ℕ) : ℤ) < k) :
    homflyZSlice R k (MarkovBraid.ringHomfly R ⟨n, w.toBraid⟩) = 0 := by
  rw [← ringHomflyUnknot_mul_ringReducedHomfly, homflyZSlice_ringHomflyUnknot_mul,
    homflyZSlice_ringReducedHomfly_toBraid_eq_zero_of_gt R w (by omega), mul_zero]

end MarkovBraid

/-! ### 4. Exact $z$-slices of trivial links and sharpness witnesses -/

namespace KnotTheory

open LaurentPolynomial

/-- Exact $z^k$-slice formula for powers of the universal unknot factor `ringHomflyUnknot R ^ n`:
supported solely at $k = -n$ with slice $(a - a^{-1})^n$. -/
@[simp, grind =] theorem homflyZSlice_ringHomflyUnknot_pow (R : Type*) [CommRing R] (n : ℕ)
    (k : ℤ) :
    homflyZSlice R k (ringHomflyUnknot R ^ n) =
      if k = -(n : ℤ) then (T 1 - T (-1)) ^ n else 0 := by
  have hpow : ringHomflyUnknot R ^ n =
      homflyIncludeA R ((T 1 - T (-1)) ^ n) * C (T (-(n : ℤ))) := by
    rw [ringHomflyUnknot_def, mul_pow, map_pow, map_sub, homflyIncludeA_T, homflyIncludeA_T,
      ← map_pow, T_pow, mul_neg_one]
  rw [hpow, homflyZSlice_homflyIncludeA_mul, homflyZSlice_C_T, mul_ite, mul_one, mul_zero]
  split_ifs <;> [rfl; omega; omega; rfl]

/-- Exact $z^k$-slice formula for `intHomflyUnknot ^ n`. -/
@[simp, grind =] theorem homflyZSlice_intHomflyUnknot_pow (n : ℕ) (k : ℤ) :
    homflyZSlice ℤ k (intHomflyUnknot ^ n) =
      if k = -(n : ℤ) then (T 1 - T (-1)) ^ n else 0 := by
  rw [intHomflyUnknot_def, homflyZSlice_ringHomflyUnknot_pow]

end KnotTheory

namespace MarkovBraid

open KnotTheory LaurentPolynomial

/-- Exact $z^k$-slice formula for the $(n + 1)$-component trivial braid `⟨n, 1⟩` over any
commutative ring `R`. -/
theorem homflyZSlice_ringReducedHomfly_one (R : Type*) [CommRing R] (n : ℕ) (k : ℤ) :
    homflyZSlice R k (MarkovBraid.ringReducedHomfly R ⟨n, 1⟩) =
      if k = -(n : ℤ) then (T 1 - T (-1)) ^ n else 0 := by
  rw [ringReducedHomfly_one, homflyZSlice_ringHomflyUnknot_pow]

/-- Exact $z^k$-slice formula for `MarkovBraid.intReducedHomfly ⟨n, 1⟩`. -/
theorem homflyZSlice_intReducedHomfly_one (n : ℕ) (k : ℤ) :
    homflyZSlice ℤ k (MarkovBraid.intReducedHomfly ⟨n, 1⟩) =
      if k = -(n : ℤ) then (T 1 - T (-1)) ^ n else 0 := by
  rw [intReducedHomfly_one, homflyZSlice_intHomflyUnknot_pow]

/-- **Simultaneous sharpness witness over any nontrivial commutative ring `R`**: on the
$(n + 1)$-component trivial braid `⟨n, 1⟩` (and empty braid word `[] : BraidWord (n + 1)` of
length `0`), the $z^{-n}$-slice at $k = 1 - c(\langle n, 1 \rangle) = \ell([]) - n = -n$ equals
$(a - a^{-1})^n \neq 0$. -/
theorem homflyZSlice_neg_nat_ringReducedHomfly_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) :
    homflyZSlice R (-(n : ℤ)) (MarkovBraid.ringReducedHomfly R ⟨n, 1⟩) ≠ 0 := by
  intro h0
  rw [homflyZSlice_ringReducedHomfly_one, ite_eq_left rfl] at h0
  refine MarkovBraid.ringReducedHomfly_ne_zero R ⟨n, 1⟩ (ext_homflyZSlice fun k ↦ ?_)
  rw [homflyZSlice_ringReducedHomfly_one, map_zero, h0, ite_self]

/-- Simultaneous sharpness witness over `ℤ` at $k = -n$ on `⟨n, 1⟩`. -/
theorem homflyZSlice_neg_nat_intReducedHomfly_one_ne_zero (n : ℕ) :
    homflyZSlice ℤ (-(n : ℤ)) (MarkovBraid.intReducedHomfly ⟨n, 1⟩) ≠ 0 := by
  simpa only [ringReducedHomfly_int] using
    homflyZSlice_neg_nat_ringReducedHomfly_one_ne_zero ℤ n

/-- **Exactness of the $(a - a^{-1})^{c - 1}$ divisibility exponent**: on the $(n + 1)$-component
trivial braid `⟨n, 1⟩`, $(a - a^{-1})^{n + 1}$ does not divide the minimum-$z$ slice
`homflyZSlice ℤ (-n) (intReducedHomfly ⟨n, 1⟩) = (a - a⁻¹) ^ n`. -/
theorem not_T_one_sub_T_neg_one_pow_succ_dvd_homflyZSlice_intReducedHomfly_one (n : ℕ) :
    ¬ ((T 1 - T (-1) : ℤ[T;T⁻¹]) ^ (n + 1)) ∣
      homflyZSlice ℤ (-(n : ℤ)) (MarkovBraid.intReducedHomfly ⟨n, 1⟩) := by
  have hne : (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ n ≠ 0 := by
    have h := homflyZSlice_neg_nat_intReducedHomfly_one_ne_zero n
    rwa [homflyZSlice_intReducedHomfly_one, ite_eq_left rfl] at h
  rw [homflyZSlice_intReducedHomfly_one, ite_eq_left rfl]
  rintro ⟨q, hq⟩
  have h1 : (1 : ℤ[T;T⁻¹]) = (T 1 - T (-1)) * q :=
    mul_left_cancel₀ hne (by rw [mul_one]; linear_combination hq - (by rw [pow_succ]; ring :
      (T 1 - T (-1) : ℤ[T;T⁻¹]) ^ (n + 1) * q = (T 1 - T (-1)) ^ n * ((T 1 - T (-1)) * q)))
  have hev := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h1
  simp at hev

/-- **Positive-$z$ sharpness witness on a nontrivial knot**: for the positive trefoil braid word
`[(0, 1), (0, 1), (0, 1)] : BraidWord 2` of length `3` on `2` strands, Morton's upper bound
$\ell(w) - n = 3 - 1 = 2$ is attained with nonzero $z^2$-slice `T (-2) ≠ 0`. -/
theorem homflyZSlice_two_intReducedHomfly_trefoil_ne_zero :
    homflyZSlice ℤ 2
      (MarkovBraid.intReducedHomfly
        ⟨1, BraidWord.toBraid ([((0 : Fin 1), (1 : ℤˣ)), (0, 1), (0, 1)] : BraidWord 2)⟩) ≠ 0 := by
  have hbraid :
      BraidWord.toBraid ([((0 : Fin 1), (1 : ℤˣ)), (0, 1), (0, 1)] : BraidWord 2) =
        BraidGroup.sigma (n := 2) 0 ^ (3 : ℤ) := by
    rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
      BraidWord.toBraid_nil, Units.val_one, zpow_one, mul_one,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_three]
  have hmk : (⟨1, BraidGroup.sigma (n := 2) 0 ^ (3 : ℤ)⟩ : MarkovBraid) = twoStrand 3 := by
    rw [twoStrand_def]
  rw [hbraid, hmk, intReducedHomfly_twoStrand_three]
  have hslice : homflyZSlice ℤ 2 (T (-2) * C (T 2) + 2 * T (-2) - T (-4) : ℤ[T;T⁻¹][T;T⁻¹]) =
      T (-2) := by
    rw [map_sub, map_add, homflyZSlice_T_mul, homflyZSlice_C_T,
      show (2 : ℤ[T;T⁻¹][T;T⁻¹]) * T (-2) = ((2 : ℤ) • T (-2)) by simp [two_smul, two_mul],
      map_zsmul, homflyZSlice_T, homflyZSlice_T]
    simp
  rw [hslice]
  intro h0
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff (-2)) h0
  simp [T_apply] at hc

end MarkovBraid

end TauCeti
