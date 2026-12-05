module

public import PaperLib.AlgebraicGeometry.Singularity.CyclicQuotient.RiemenschneiderDuality
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic

import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# Dual Hilbert Bases and Dual Regular Triangulation Fans for Cyclic Quotient Cones

Dual toric geometry and Hilbert-basis theory (under standard Lean axioms) for two-dimensional
cyclic quotient surface singularities `σ_{n,q} = Cone((1, 0), (-q, n)) ⊂ ℝ²` (`0 < q < n`,
`gcd(n, q) = 1`), developing:

1. **Dual Hilbert-basis lattice chain `hjDualVec a`**: consecutive determinant `-1`, skip-one
   determinant `-a_i`, strict negativity `finTwoDet (w^i) (w^j) < 0` for `i < j`, terminal vector
   `w^{m+1} = (n, q)`, strict monotonicity of first coordinates, nonnegativity, and strict
   antitonicity of the dual pairing `-(q : ℤ) * w_i 0 + (n : ℤ) * w_i 1`.
2. **Real dual cone and dual semigroup characterization**: exact equality
   `σ_{n,q}^∨ = Cone((0, 1), (n, q))` and the explicit additive monoid isomorphism
   `dualSemigroup stdIntLattice2 (cyclicQuotientCone n q) ≃+ planarTwoRayMonoid ![0, 1] ![n, q]`.
3. **Dual regular triangulation fan `dualResolutionFan n q`**: unimodular cones
   `Cone(w^{i+1}, w^i)` forming a regular finite fan subdividing `Fan.ofCone` of `σ_{n,q}^∨` with
   support `σ_{n,q}^∨`.
4. **Hilbert basis theorem and embedding dimension**: exact identification of the image of
   `hjDualVec (hjExpand n (n - q))` with `twoRayHilbertFinset ![0, 1] ![n, q]`, cardinality
   `(hjExpand n (n - q)).length + 2`, and Riemenschneider's embedding-dimension formula
   `3 + ∑ (b_i - 2)`.

## Main definitions

- `PaperLib.CyclicQuotient.hjDualVec`: dual Hilbert-basis lattice chain
  `w⁰, w¹, ..., w^{m+1} ∈ ℤ²`.
- `PaperLib.CyclicQuotient.planarDotChar`,
  `PaperLib.CyclicQuotient.dualSemigroupCyclicQuotientEquiv`: planar integer dot-product
  character and explicit additive monoid isomorphism identifying the dual semigroup of `σ_{n,q}`
  with `planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)]`.
- `PaperLib.CyclicQuotient.dualResolutionCones`, `PaperLib.CyclicQuotient.dualResolutionFan`:
  maximal unimodular cones and dual regular triangulation fan of `σ_{n,q}^∨`.

## Main results

- `PaperLib.CyclicQuotient.finTwoDet_hjDualVec_succ`,
  `PaperLib.CyclicQuotient.finTwoDet_hjDualVec_add_two`,
  `PaperLib.CyclicQuotient.finTwoDet_hjDualVec_lt`, `PaperLib.CyclicQuotient.hjDualVec_last_eq`,
  `PaperLib.CyclicQuotient.hjDualVec_fst_strictMono`, `PaperLib.CyclicQuotient.hjDualVec_nonneg`,
  `PaperLib.CyclicQuotient.hjDualVec_dualDot_strictAnti`:
  determinant identities, terminal vector `(n, q)`, coordinate monotonicity, nonnegativity, and
  dual-pairing antitonicity along `hjDualVec`.
- `PaperLib.CyclicQuotient.cyclicQuotientDualCone_eq`,
  `PaperLib.CyclicQuotient.isToricCone_cyclicQuotientDualCone`:
  two-ray description and toricity of `σ_{n,q}^∨`.
- `PaperLib.CyclicQuotient.dualResolutionCones_inf_isFaceOf`,
  `PaperLib.CyclicQuotient.dualResolutionFan_isSubdivision`,
  `PaperLib.CyclicQuotient.support_dualResolutionFan`,
  `PaperLib.CyclicQuotient.dualResolutionFan_isRegular`:
  regular fan structure and subdivision of `σ_{n,q}^∨`.
- `PaperLib.CyclicQuotient.hjDualVec_image_eq_twoRayHilbertFinset`,
  `PaperLib.CyclicQuotient.card_twoRayHilbertFinset_cyclicQuotient`,
  `PaperLib.CyclicQuotient.card_twoRayHilbertFinset_cyclicQuotient_eq_sum`:
  Hilbert basis theorem for `σ_{n,q}^∨ ∩ ℤ²` and Riemenschneider's embedding-dimension formula.
- `PaperLib.CyclicQuotient.twoRayHilbertFinset_two_one`,
  `PaperLib.CyclicQuotient.twoRayHilbertFinset_eighteen_eleven`,
  `PaperLib.CyclicQuotient.cyclicQuotient_eighteen_eleven_invariants`:
  verified Hilbert-basis and invariant computations for `(n, q) = (2, 1)` and `(18, 11)`.

## References

- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Amer. Math. Soc., Providence,
  RI, 2011, doi:10.1090/gsm/124.
- T. Oda, *Convex Bodies and Algebraic Geometry*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-642-72547-0.
- O. Riemenschneider, *Deformationen von Quotientensingularitäten (nach zyklischen Gruppen)*,
  Math. Ann. (1974), doi:10.1007/bf01351850.

## Tags

cyclic quotient singularities, dual cone, Hilbert basis, Hirzebruch–Jung, regular fan
-/

public section

namespace PaperLib.CyclicQuotient

open TauCeti TauCeti.Toric

/-! ### 1. Dual Hilbert-Basis Lattice Chain -/

section DualChain

private lemma list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma coprime_sub_right {n q : ℕ} (hqn : q ≤ n) (hcop : Nat.Coprime n q) :
    Nat.Coprime n (n - q) :=
  (Nat.coprime_self_sub_right hqn).mpr hcop

/-- The **dual Hilbert-basis lattice chain** `w⁰, w¹, ..., w^{m+1} ∈ ℤ²` attached to a
coefficient list `a : List ℤ`: `w⁰ = (0, 1)`, `w¹ = (1, 1)`, and
`w^{k+2} = a_k • w^{k+1} - w^k`. -/
def hjDualVec (a : List ℤ) : ℕ → Fin 2 → ℤ
  | 0 => ![0, 1]
  | 1 => ![1, 1]
  | k + 2 => a.getD k 0 • hjDualVec a (k + 1) - hjDualVec a k

@[simp, grind =] theorem hjDualVec_zero (a : List ℤ) : hjDualVec a 0 = ![0, 1] := by rfl

@[simp, grind =] theorem hjDualVec_one (a : List ℤ) : hjDualVec a 1 = ![1, 1] := by rfl

@[simp, grind =] theorem hjDualVec_add_two (a : List ℤ) (k : ℕ) :
    hjDualVec a (k + 2) = a.getD k 0 • hjDualVec a (k + 1) - hjDualVec a k := by rfl

/-- Consecutive vectors in `hjDualVec a` have determinant `-1`. -/
@[simp]
theorem finTwoDet_hjDualVec_succ (a : List ℤ) (i : ℕ) :
    finTwoDet (hjDualVec a i) (hjDualVec a (i + 1)) = -1 := by
  induction i with
  | zero => simp [finTwoDet_vecCons]
  | succ i ih =>
    rw [hjDualVec_add_two, sub_eq_add_neg, finTwoDet_add_right, finTwoDet_smul_right,
      finTwoDet_self, mul_zero, zero_add, finTwoDet_neg_right, finTwoDet_swap, neg_neg, ih]

/-- Skip-one determinant along `hjDualVec a`: `det(wⁱ, w^{i+2}) = -a_i`. -/
theorem finTwoDet_hjDualVec_add_two (a : List ℤ) (i : ℕ) :
    finTwoDet (hjDualVec a i) (hjDualVec a (i + 2)) = -a.getD i 0 := by
  rw [hjDualVec_add_two, sub_eq_add_neg, finTwoDet_add_right, finTwoDet_smul_right,
    finTwoDet_hjDualVec_succ, mul_neg_one, finTwoDet_neg_right, finTwoDet_self, neg_zero, add_zero]

/-- When all entries of `a` are at least `2`, every pair `i < j ≤ a.length + 1` in `hjDualVec a`
has strictly negative determinant `finTwoDet (wⁱ) (wʲ) < 0`. -/
theorem finTwoDet_hjDualVec_lt {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {i j : ℕ} (hij : i < j)
    (hj : j ≤ a.length + 1) : finTwoDet (hjDualVec a i) (hjDualVec a j) < 0 := by
  set d := j - i
  have hj_eq : j = i + d := by omega
  rw [hj_eq]
  let g : ℕ → ℤ := fun k ↦ -finTwoDet (hjDualVec a i) (hjDualVec a (i + k))
  have hg0 : 0 ≤ g 0 := by simp [g]
  have hg1 : g 0 < g 1 := by simp [g]
  have hrec : ∀ k < (a.drop i).length,
      g (k + 2) = (a.drop i).getD k 0 * g (k + 1) - g k := fun k hk ↦ by
    have hik : i + k < a.length := by rw [List.length_drop] at hk; omega
    have hget : (a.drop i).getD k 0 = a.getD (i + k) 0 := by
      rw [list_getD_eq _ _ hk, List.getElem_drop, list_getD_eq _ _ hik]
    simp only [g, hget, show i + (k + 2) = (i + k) + 2 by omega,
      show i + (k + 1) = (i + k) + 1 by omega, hjDualVec_add_two, sub_eq_add_neg,
      finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_neg_right]
    ring
  have hdrop : ∀ x ∈ a.drop i, 2 ≤ x := fun x hx ↦ ha x (List.mem_of_mem_drop hx)
  have hd_le : d - 1 ≤ (a.drop i).length := by rw [List.length_drop]; omega
  obtain ⟨hnn, hlt⟩ := recurrence_strictMono_of_two_le hdrop g hg0 hg1 hrec (d - 1) hd_le
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at hlt
  have hpos : 0 < g d := lt_of_le_of_lt hnn hlt
  simpa only [g, neg_pos] using hpos

/-- For coprime `0 < q < n`, the terminal vector of `hjDualVec (hjExpand n (n - q))` equals
`(n, q)`. -/
theorem hjDualVec_last_eq {n q : ℕ} (hq : 0 < q) (hqn : q < n) (hcop : Nat.Coprime n q) :
    hjDualVec (hjExpand n (n - q)) ((hjExpand n (n - q)).length + 1) = ![(n : ℤ), (q : ℤ)] := by
  set a := hjExpand n (n - q)
  have hp : 0 < n - q := by omega
  have hpn : n - q < n := by omega
  have hcop' : Nat.Coprime n (n - q) := coprime_sub_right hqn.le hcop
  have hne : a ≠ [] := hjExpand_ne_nil hp hpn hcop'
  have hmat := (hjRecurrence_eq_hjMatrix a (hjDualVec a) (hjDualVec_add_two a) a.length le_rfl).1
  rw [List.take_length, hjMatrix_zero_zero, minusContinuant_reverse, hjMatrix_reverse_zero_one hne,
    minusContinuant_hjExpand hp hpn hcop', minusContinuant_tail_hjExpand hp hpn hcop'] at hmat
  rw [hmat]
  ext i; fin_cases i
  · simp
  · simp; omega

/-- When all entries of `a` are at least `2`, the first coordinate of `hjDualVec a` is strictly
increasing on `0 ≤ i < j ≤ a.length + 1`. -/
theorem hjDualVec_fst_strictMono {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {i j : ℕ} (hij : i < j)
    (hj : j ≤ a.length + 1) : hjDualVec a i 0 < hjDualVec a j 0 := by
  let g : ℕ → ℤ := fun k ↦ hjDualVec a k 0
  have hstep : ∀ k ≤ a.length, g k < g (k + 1) := fun k hk ↦
    (recurrence_strictMono_of_two_le ha g (by simp [g]) (by simp [g])
      (fun m _ ↦ by simp [g]) k hk).2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact hstep i (by omega)
  | succ d ih =>
    exact lt_trans (ih (by omega) (by omega)) (hstep (i + d + 1) (by omega))

private lemma hjDualVec_snd_ge_one {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {i : ℕ}
    (hi : i ≤ a.length + 1) : 1 ≤ hjDualVec a i 1 := by
  have hmono : ∀ k ≤ a.length, 1 ≤ hjDualVec a k 1 ∧ hjDualVec a k 1 ≤ hjDualVec a (k + 1) 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, hle⟩ := ih (Nat.le_of_succ_le hk)
      have h2 : 2 ≤ a.getD k 0 := ha _ (by rw [list_getD_eq _ _ hk]; exact List.getElem_mem hk)
      refine ⟨le_trans h1 hle, ?_⟩
      simp only [hjDualVec_add_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpos
  · simp
  · have h := hmono (i - 1) (by omega)
    have hi_eq : i - 1 + 1 = i := by omega
    rw [hi_eq] at h
    exact le_trans h.1 h.2

/-- When all entries of `a` are at least `2`, every vector `hjDualVec a i` (`i ≤ a.length + 1`)
lies in the nonnegative integer quadrant `ℕ²`. -/
theorem hjDualVec_nonneg {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {i : ℕ} (hi : i ≤ a.length + 1)
    (c : Fin 2) : 0 ≤ hjDualVec a i c := by
  fin_cases c
  · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpos
    · simp
    · exact le_of_lt (by simpa using hjDualVec_fst_strictMono ha hpos hi)
  · exact le_trans zero_le_one (hjDualVec_snd_ge_one ha hi)

/-- For coprime `0 < q < n`, the dual pairing `-(q : ℤ) * w_i 0 + (n : ℤ) * w_i 1` is strictly
decreasing along `w = hjDualVec (hjExpand n (n - q))` on `0 ≤ i < j ≤ length + 1`, from `n` down
to `0`. -/
theorem hjDualVec_dualDot_strictAnti {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) {i j : ℕ} (hij : i < j)
    (hj : j ≤ (hjExpand n (n - q)).length + 1) :
    -(q : ℤ) * hjDualVec (hjExpand n (n - q)) j 0 +
        (n : ℤ) * hjDualVec (hjExpand n (n - q)) j 1 <
      -(q : ℤ) * hjDualVec (hjExpand n (n - q)) i 0 +
        (n : ℤ) * hjDualVec (hjExpand n (n - q)) i 1 := by
  set a := hjExpand n (n - q)
  set m := a.length + 1
  have hp : 0 < n - q := by omega
  have hpn : n - q < n := by omega
  have hcop' : Nat.Coprime n (n - q) := coprime_sub_right hqn.le hcop
  have ha : ∀ x ∈ a, 2 ≤ x := fun _ hx ↦ two_le_of_mem_hjExpand hp hpn hcop' hx
  have hlast : hjDualVec a m = ![(n : ℤ), (q : ℤ)] := hjDualVec_last_eq hq hqn hcop
  have hdot : ∀ k, -(q : ℤ) * hjDualVec a k 0 + (n : ℤ) * hjDualVec a k 1 =
      finTwoDet (hjDualVec a m) (hjDualVec a k) := fun k ↦ by
    rw [hlast, finTwoDet_apply]; simp; ring
  rw [hdot j, hdot i]
  let e : ℕ → ℤ := fun t ↦ finTwoDet (hjDualVec a m) (hjDualVec a (m - t))
  have he0 : 0 ≤ e 0 := by simp [e]
  have he1 : e 0 < e 1 := by
    simp only [e, Nat.sub_zero, finTwoDet_self, show m - 1 = a.length by omega]
    rw [finTwoDet_swap, finTwoDet_hjDualVec_succ]; norm_num
  have harev : ∀ x ∈ a.reverse, 2 ≤ x := fun x hx ↦ ha x (List.mem_reverse.mp hx)
  have hrec : ∀ t < a.reverse.length,
      e (t + 2) = a.reverse.getD t 0 * e (t + 1) - e t := fun t ht ↦ by
    rw [List.length_reverse] at ht
    have hidx : m - (t + 2) + 2 = m - t := by omega
    have hidx1 : m - (t + 2) + 1 = m - (t + 1) := by omega
    have hget : a.reverse.getD t 0 = a.getD (m - (t + 2)) 0 := by
      rw [list_getD_eq _ _ (by rw [List.length_reverse]; exact ht),
        List.getElem_reverse, list_getD_eq _ _ (by omega)]
      congr 1; omega
    have hw := hjDualVec_add_two a (m - (t + 2))
    rw [hidx, hidx1, ← hget] at hw
    have hw' : hjDualVec a (m - (t + 2)) =
        a.reverse.getD t 0 • hjDualVec a (m - (t + 1)) - hjDualVec a (m - t) := by
      ext c; have hc := congrFun hw c
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢; linarith
    simp only [e, hw', sub_eq_add_neg, finTwoDet_add_right, finTwoDet_smul_right,
      finTwoDet_neg_right]
  have hstep : ∀ t < m, e t < e (t + 1) := fun t ht ↦
    (recurrence_strictMono_of_two_le harev e he0 he1 hrec t (by rw [List.length_reverse]; omega)).2
  have hlt_rev : e (m - j) < e (m - i) := by
    have hlt' : m - j < m - i := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt'
    have hbound : m - j + d < m := by omega
    have hd_eq : m - i = m - j + d + 1 := by omega
    rw [hd_eq]
    clear hd hd_eq hlt'
    induction d with
    | zero => exact hstep (m - j) hbound
    | succ d ih =>
      exact lt_trans (ih (by omega)) (hstep (m - j + d + 1) hbound)
  simpa [e, Nat.sub_sub_self hj, Nat.sub_sub_self (le_trans hij.le hj)] using hlt_rev

end DualChain

/-! ### 2. Real Dual Cone and Dual Semigroup Characterization -/

section DualConeAndSemigroup

/-- **Real dual cone of `cyclicQuotientCone n q`**: for `0 < n`, the dual cone
`{w ∈ ℝ² | ∀ u ∈ σ_{n,q}, w 0 * u 0 + w 1 * u 1 ≥ 0}` equals
`planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)])`. -/
theorem cyclicQuotientDualCone_eq {n : ℕ} (hn : 0 < n) (q : ℕ) :
    {w : Fin 2 → ℝ | ∀ u ∈ cyclicQuotientCone n q, 0 ≤ w 0 * u 0 + w 1 * u 1} =
      (planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)]) :
        Set (Fin 2 → ℝ)) := by
  have hdet : 0 < finTwoDet (intCastVec ![(n : ℤ), (q : ℤ)]) (intCastVec ![0, 1]) := by
    rw [finTwoDet_intCastVec, finTwoDet_vecCons]
    simp only [mul_one, mul_zero, sub_zero, Int.cast_natCast, Nat.cast_pos]
    exact hn
  ext w
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, planarTwoRayCone_comm, mem_planarTwoRayCone_iff_det hdet]
  have h1 : finTwoDet (intCastVec ![(n : ℤ), (q : ℤ)]) w =
      -(q : ℝ) * w 0 + (n : ℝ) * w 1 := by
    simp [finTwoDet_apply]; ring
  have h2 : finTwoDet w (intCastVec ![0, 1]) = w 0 := by
    simp [finTwoDet_apply]
  rw [h1, h2]
  constructor
  · intro hw
    have h0 := hw (intCastVec ![1, 0])
      (by rw [cyclicQuotientCone_def]; exact fst_mem_planarTwoRayCone _ _)
    have hq := hw (intCastVec ![-(q : ℤ), (n : ℤ)])
      (by rw [cyclicQuotientCone_def]; exact snd_mem_planarTwoRayCone _ _)
    simp only [intCastVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
      Int.cast_zero, Int.cast_neg, Int.cast_natCast] at h0 hq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hq, h0⟩ u hu
    rw [cyclicQuotientCone_def, mem_planarTwoRayCone_iff_exists] at hu
    obtain ⟨s, t, hs, ht, rfl⟩ := hu
    have hid : w 0 * (s • intCastVec ![1, 0] + t • intCastVec ![-(q : ℤ), (n : ℤ)]) 0 +
        w 1 * (s • intCastVec ![1, 0] + t • intCastVec ![-(q : ℤ), (n : ℤ)]) 1 =
        s * w 0 + t * (-(q : ℝ) * w 0 + (n : ℝ) * w 1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCastVec_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
      ring
    rw [hid]
    exact add_nonneg (mul_nonneg hs h0) (mul_nonneg ht hq)

/-- The additive character `(Fin 2 → ℤ) →+ ℤ` induced by pairing with `w : Fin 2 → ℤ` via
`planarDot`. -/
def planarDotChar (w : Fin 2 → ℤ) : (Fin 2 → ℤ) →+ ℤ where
  toFun v := planarDot w v
  map_zero' := planarDot_zero_right w
  map_add' u v := planarDot_add_right w u v

/-- Defining formula for `planarDotChar`. -/
theorem planarDotChar_def (w v : Fin 2 → ℤ) : planarDotChar w v = planarDot w v := by rfl

@[simp]
theorem planarDotChar_apply (w v : Fin 2 → ℤ) : planarDotChar w v = planarDot w v := by rfl

private lemma mem_dualSemigroup_cyclicQuotientCone_iff (n q : ℕ) (m : (Fin 2 → ℤ) →+ ℤ) :
    m ∈ dualSemigroup stdIntLattice2 (cyclicQuotientCone n q) ↔
      0 ≤ m ![1, 0] ∧ 0 ≤ m ![-(q : ℤ), (n : ℤ)] := by
  have hhull : cyclicQuotientCone n q =
      PointedCone.hull ℝ (intCastVec (d := 2) '' ({![1, 0], ![-(q : ℤ), (n : ℤ)]} :
        Set (Fin 2 → ℤ))) := by
    rw [cyclicQuotientCone_def, planarTwoRayCone_def]
    congr 1; ext x; simp
  rw [hhull, mem_dualSemigroup_hull_image]
  simp

private lemma char_apply_eq (m : (Fin 2 → ℤ) →+ ℤ) (v : Fin 2 → ℤ) :
    m v = planarDot ![m ![1, 0], m ![0, 1]] v := by
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℤ) + v 1 • (![0, 1] : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id,
    planarDot_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma mem_dualMonoid_iff {n q : ℕ} (hn : 0 < n) (z : Fin 2 → ℤ) :
    z ∈ planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)] ↔
      0 ≤ z 0 ∧ 0 ≤ -(q : ℤ) * z 0 + (n : ℤ) * z 1 := by
  have hdet : 0 < finTwoDet ![(n : ℤ), (q : ℤ)] ![0, 1] := by
    simp only [finTwoDet_vecCons, mul_one, mul_zero, sub_zero, Int.natCast_pos]
    exact hn
  rw [planarTwoRayMonoid_comm, mem_planarTwoRayMonoid_iff_det hdet]
  have h1 : finTwoDet ![(n : ℤ), (q : ℤ)] z = -(q : ℤ) * z 0 + (n : ℤ) * z 1 := by
    simp [finTwoDet_apply]; ring
  have h2 : finTwoDet z ![0, 1] = z 0 := by simp [finTwoDet_apply]
  rw [h1, h2, and_comm]

/-- Explicit additive monoid isomorphism identifying the dual semigroup
`dualSemigroup stdIntLattice2 (cyclicQuotientCone n q)` with the planar two-ray lattice monoid
`planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)]` for `0 < n`. -/
noncomputable def dualSemigroupCyclicQuotientEquiv {n : ℕ} (hn : 0 < n) (q : ℕ) :
    dualSemigroup stdIntLattice2 (cyclicQuotientCone n q) ≃+
      planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)] where
  toFun m :=
    ⟨![m.1 ![1, 0], m.1 ![0, 1]], by
      obtain ⟨h0, h1⟩ := (mem_dualSemigroup_cyclicQuotientCone_iff n q m.1).mp m.2
      rw [char_apply_eq m.1 ![-(q : ℤ), (n : ℤ)], planarDot_vecCons] at h1
      rw [mem_dualMonoid_iff hn]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨h0, by linarith⟩⟩
  invFun w :=
    ⟨planarDotChar w.1, by
      obtain ⟨h0, h1⟩ := (mem_dualMonoid_iff hn w.1).mp w.2
      rw [mem_dualSemigroup_cyclicQuotientCone_iff]
      simp only [planarDotChar_apply, planarDot_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩⟩
  left_inv m := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro v
    exact (char_apply_eq m.1 v).symm
  right_inv w := by
    ext i; fin_cases i <;> simp [planarDot_apply]
  map_add' m₁ m₂ := by
    ext i; fin_cases i <;> simp

@[simp]
theorem dualSemigroupCyclicQuotientEquiv_apply_zero {n : ℕ} (hn : 0 < n) (q : ℕ)
    (m : dualSemigroup stdIntLattice2 (cyclicQuotientCone n q)) :
    (dualSemigroupCyclicQuotientEquiv hn q m : Fin 2 → ℤ) 0 = m.1 ![1, 0] := by rfl

@[simp]
theorem dualSemigroupCyclicQuotientEquiv_apply_one {n : ℕ} (hn : 0 < n) (q : ℕ)
    (m : dualSemigroup stdIntLattice2 (cyclicQuotientCone n q)) :
    (dualSemigroupCyclicQuotientEquiv hn q m : Fin 2 → ℤ) 1 = m.1 ![0, 1] := by rfl

@[simp]
theorem dualSemigroupCyclicQuotientEquiv_symm_apply {n : ℕ} (hn : 0 < n) (q : ℕ)
    (w : planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)]) (v : Fin 2 → ℤ) :
    ((dualSemigroupCyclicQuotientEquiv hn q).symm w : (Fin 2 → ℤ) →+ ℤ) v =
      planarDot w.1 v := by rfl

/-- For `0 < n`, the dual cyclic quotient cone
`planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)])` is a toric cone for
`intCastVec (d := 2)`. -/
theorem isToricCone_cyclicQuotientDualCone {n : ℕ} (hn : 0 < n) (q : ℕ) :
    IsToricCone (intCastVec (d := 2))
      (planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)])) := by
  rw [intCastVec_def]
  exact isToricCone_planarTwoRayCone_of_det_ne_zero (by
    rw [finTwoDet_vecCons]; simp only [zero_mul, one_mul, zero_sub, neg_ne_zero]
    exact_mod_cast hn.ne')

end DualConeAndSemigroup

/-! ### 3. Dual Regular Triangulation Fan -/

section DualRegularFan

/-- The set of `a.length + 1` maximal unimodular two-dimensional cones `Cone(w^{i+1}, w^i)` spanned
by consecutive dual Hilbert-basis chain vectors `hjDualVec a` (positively oriented since
`finTwoDet (w^{i+1}) (w^i) = 1`). -/
noncomputable def dualResolutionCones (a : List ℤ) : Set (PointedCone ℝ (Fin 2 → ℝ)) :=
  Set.range fun i : Fin (a.length + 1) ↦
    planarTwoRayCone (intCastVec (hjDualVec a (i.1 + 1))) (intCastVec (hjDualVec a i.1))

/-- Defining formula for `dualResolutionCones`. -/
theorem dualResolutionCones_def (a : List ℤ) :
    dualResolutionCones a =
      Set.range fun i : Fin (a.length + 1) ↦
        planarTwoRayCone (intCastVec (hjDualVec a (i.1 + 1)))
          (intCastVec (hjDualVec a i.1)) := by rfl

/-- Membership characterization for `dualResolutionCones`. -/
theorem mem_dualResolutionCones_iff {a : List ℤ} {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    σ ∈ dualResolutionCones a ↔
      ∃ i : Fin (a.length + 1),
        planarTwoRayCone (intCastVec (hjDualVec a (i.1 + 1)))
          (intCastVec (hjDualVec a i.1)) = σ := by rfl

/-- `dualResolutionCones a` is a finite set of cones. -/
theorem finite_dualResolutionCones (a : List ℤ) : (dualResolutionCones a).Finite :=
  Set.finite_range _

private lemma finTwoDet_hjDualVec_succ_swap (a : List ℤ) (k : ℕ) :
    finTwoDet (hjDualVec a (k + 1)) (hjDualVec a k) = 1 := by
  rw [finTwoDet_swap, finTwoDet_hjDualVec_succ]; norm_num

private lemma dualResolutionCones_inf_eq_bot {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x)
    {i j : Fin (a.length + 1)} (hij : i.1 + 1 < j.1) :
    planarTwoRayCone (intCastVec (hjDualVec a (i.1 + 1))) (intCastVec (hjDualVec a i.1)) ⊓
      planarTwoRayCone (intCastVec (hjDualVec a (j.1 + 1))) (intCastVec (hjDualVec a j.1)) =
      ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hxi, hxj⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩
  obtain ⟨s, t, hs, ht, rfl⟩ := mem_planarTwoRayCone_iff_exists.mp hxi
  have hdetj : 0 < finTwoDet (intCastVec (hjDualVec a (j.1 + 1)))
      (intCastVec (hjDualVec a j.1)) := by
    rw [finTwoDet_intCastVec, finTwoDet_hjDualVec_succ_swap]; norm_num
  have hge := ((mem_planarTwoRayCone_iff_det hdetj).mp hxj).2
  have hd1 : finTwoDet (intCastVec (hjDualVec a (i.1 + 1)))
      (intCastVec (hjDualVec a j.1)) < 0 := by
    rw [finTwoDet_intCastVec]
    exact_mod_cast finTwoDet_hjDualVec_lt ha hij (by omega)
  have hd2 : finTwoDet (intCastVec (hjDualVec a i.1))
      (intCastVec (hjDualVec a j.1)) < 0 := by
    rw [finTwoDet_intCastVec]
    exact_mod_cast finTwoDet_hjDualVec_lt ha (by omega) (by omega)
  rw [finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left] at hge
  have hs0 : s = 0 := by nlinarith
  have ht0 : t = 0 := by nlinarith
  simp [hs0, ht0]

/-- Any two maximal cones in `dualResolutionCones a` (for `∀ x ∈ a, 2 ≤ x`) meet in a face of the
first cone. -/
theorem dualResolutionCones_inf_isFaceOf {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x)
    {σ τ : PointedCone ℝ (Fin 2 → ℝ)}
    (hσ : σ ∈ dualResolutionCones a) (hτ : τ ∈ dualResolutionCones a) :
    (σ ⊓ τ).IsFaceOf σ := by
  obtain ⟨i, rfl⟩ := hσ
  obtain ⟨j, rfl⟩ := hτ
  dsimp only
  have hdet_ne : ∀ k : ℕ, finTwoDet (intCastVec (hjDualVec a (k + 1)))
      (intCastVec (hjDualVec a k)) ≠ 0 := fun k ↦ by
    rw [finTwoDet_intCastVec, finTwoDet_hjDualVec_succ_swap]; norm_num
  have hdet_pos : ∀ k : ℕ, 0 < finTwoDet (intCastVec (hjDualVec a (k + 1)))
      (intCastVec (hjDualVec a k)) := fun k ↦ by
    rw [finTwoDet_intCastVec, finTwoDet_hjDualVec_succ_swap]; norm_num
  by_cases heq : i.1 = j.1
  · have hij : i = j := Fin.ext heq
    subst hij
    rw [inf_idem]
  · by_cases hadj1 : i.1 + 1 = j.1
    · rw [inf_comm, ← hadj1, planarTwoRayCone_inf_eq_ray (hdet_pos (i.1 + 1)) (hdet_pos i.1)]
      exact hull_singleton_fst_isFaceOf_planarTwoRayCone (hdet_ne i.1)
    · by_cases hadj2 : j.1 + 1 = i.1
      · rw [← hadj2, planarTwoRayCone_inf_eq_ray (hdet_pos (j.1 + 1)) (hdet_pos j.1)]
        exact hull_singleton_snd_isFaceOf_planarTwoRayCone (hdet_ne (j.1 + 1))
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · rw [dualResolutionCones_inf_eq_bot ha (by omega)]
          exact (salient_planarTwoRayCone_of_det_ne_zero (hdet_ne i.1)).bot_isFaceOf
        · rw [inf_comm, dualResolutionCones_inf_eq_bot ha (by omega)]
          exact (salient_planarTwoRayCone_of_det_ne_zero (hdet_ne i.1)).bot_isFaceOf

/-- The **dual regular triangulation fan** of the dual cyclic quotient cone `σ_{n,q}^∨`, generated
by the `(hjExpand n (n - q)).length + 1` unimodular 2D cones `Cone(w^{i+1}, w^i)` spanned by
consecutive Hilbert-basis vectors `hjDualVec (hjExpand n (n - q))`. -/
noncomputable def dualResolutionFan (n q : ℕ) (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) : Fan (intCastVec (d := 2)) :=
  Fan.ofCones stdIntLattice2 (dualResolutionCones (hjExpand n (n - q)))
    (finite_dualResolutionCones (hjExpand n (n - q)))
    (by
      rintro _ ⟨i, rfl⟩
      rw [intCastVec_def]
      exact isToricCone_planarTwoRayCone_of_det_ne_zero (by
        rw [finTwoDet_hjDualVec_succ_swap]; norm_num))
    (fun _ _ hσ hτ ↦
      dualResolutionCones_inf_isFaceOf
        (fun _ hx ↦ two_le_of_mem_hjExpand (by omega) (by omega)
          ((Nat.coprime_self_sub_right hqn.le).mpr hcop) hx)
        hσ hτ)

/-- Defining formula for `dualResolutionFan`. -/
theorem dualResolutionFan_def (n q : ℕ) (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    dualResolutionFan n q hq hqn hcop =
      Fan.ofCones stdIntLattice2 (dualResolutionCones (hjExpand n (n - q)))
        (finite_dualResolutionCones (hjExpand n (n - q)))
        (by
          rintro _ ⟨i, rfl⟩
          rw [intCastVec_def]
          exact isToricCone_planarTwoRayCone_of_det_ne_zero (by
            rw [finTwoDet_hjDualVec_succ_swap]; norm_num))
        (fun _ _ hσ hτ ↦
          dualResolutionCones_inf_isFaceOf
            (fun _ hx ↦ two_le_of_mem_hjExpand (by omega) (by omega)
              ((Nat.coprime_self_sub_right hqn.le).mpr hcop) hx)
            hσ hτ) := by rfl

/-- Characterization of the cones belonging to `dualResolutionFan n q`. -/
theorem mem_dualResolutionFan_cones {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) {τ : PointedCone ℝ (Fin 2 → ℝ)} :
    τ ∈ (dualResolutionFan n q hq hqn hcop).cones ↔
      ∃ i : Fin ((hjExpand n (n - q)).length + 1),
        τ.IsFaceOf (planarTwoRayCone
          (intCastVec (hjDualVec (hjExpand n (n - q)) (i.1 + 1)))
          (intCastVec (hjDualVec (hjExpand n (n - q)) i.1))) := by
  simp only [dualResolutionFan, Fan.mem_ofCones_cones, mem_dualResolutionCones_iff]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨_, ⟨i, rfl⟩, h⟩⟩

/-- **Dual regular fan is a subdivision** of the affine dual cone fan
`Fan.ofCone stdIntLattice2 (isToricCone_cyclicQuotientDualCone (hq.trans hqn) q)`. -/
theorem dualResolutionFan_isSubdivision {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    (dualResolutionFan n q hq hqn hcop).IsSubdivision
      (Fan.ofCone stdIntLattice2 (isToricCone_cyclicQuotientDualCone (hq.trans hqn) q)) := by
  set a := hjExpand n (n - q)
  set C := planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)])
  have ha : ∀ x ∈ a, 2 ≤ x := fun _ hx ↦
    two_le_of_mem_hjExpand (by omega) (by omega) (coprime_sub_right hqn.le hcop) hx
  have hlast : hjDualVec a (a.length + 1) = ![(n : ℤ), (q : ℤ)] :=
    hjDualVec_last_eq hq hqn hcop
  have hcone_eq : C =
      planarTwoRayCone (intCastVec (hjDualVec a (a.length + 1)))
        (intCastVec (hjDualVec a 0)) := by
    rw [planarTwoRayCone_comm, hjDualVec_zero, hlast]
  have hdet_n : 0 < finTwoDet (intCastVec (hjDualVec a (a.length + 1)))
      (intCastVec (hjDualVec a 0)) := by
    rw [hjDualVec_zero, hlast, finTwoDet_intCastVec, finTwoDet_vecCons]
    simp only [mul_one, mul_zero, sub_zero, Int.cast_natCast, Nat.cast_pos]
    exact hq.trans hqn
  have hmem_w : ∀ k ≤ a.length + 1, intCastVec (hjDualVec a k) ∈ C := by
    intro k hk
    rw [hcone_eq, mem_planarTwoRayCone_iff_det hdet_n, finTwoDet_intCastVec, finTwoDet_intCastVec]
    constructor
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · simp
      · rw [finTwoDet_swap]
        have hlt' := finTwoDet_hjDualVec_lt ha hlt le_rfl
        have : (0 : ℤ) ≤ -finTwoDet (hjDualVec a k) (hjDualVec a (a.length + 1)) := by omega
        exact_mod_cast this
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · simp
      · rw [finTwoDet_swap]
        have hlt' := finTwoDet_hjDualVec_lt ha hpos hk
        have : (0 : ℤ) ≤ -finTwoDet (hjDualVec a 0) (hjDualVec a k) := by omega
        exact_mod_cast this
  have hle_cone : ∀ i : Fin (a.length + 1),
      planarTwoRayCone (intCastVec (hjDualVec a (i.1 + 1)))
        (intCastVec (hjDualVec a i.1)) ≤ C := fun i ↦
    planarTwoRayCone_le_iff.mpr ⟨hmem_w (i.1 + 1) (by omega), hmem_w i.1 (by omega)⟩
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · obtain ⟨i, hσi⟩ := (mem_dualResolutionFan_cones hq hqn hcop).mp hσ
    exact ⟨C,
      (Fan.mem_ofCone_cones stdIntLattice2
        (isToricCone_cyclicQuotientDualCone (hq.trans hqn) q)).mpr (PointedCone.IsFaceOf.refl _),
      hσi.le.trans (hle_cone i)⟩
  · rw [dualResolutionFan, Fan.support_ofCones, Fan.support_ofCone]
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := Set.mem_iUnion₂.mp hx
      exact hle_cone i hxi
    · intro x hx
      have hx' : x ∈ C := hx
      rw [hcone_eq, mem_planarTwoRayCone_iff_det hdet_n] at hx'
      let f : ℕ → ℝ := fun k ↦ -finTwoDet (intCastVec (hjDualVec a k)) x
      have hf0 : 0 ≤ f 0 := by
        simp only [f]
        linarith [hx'.2, finTwoDet_swap (intCastVec (hjDualVec a 0)) x]
      have hflast : f (a.length + 1) ≤ 0 := by simp only [f]; linarith [hx'.1]
      obtain ⟨i, hi, hfi, hfi1⟩ := exists_sign_change_of_le f (Nat.succ_pos _) hf0 hflast
      have hdet_i : 0 < finTwoDet (intCastVec (hjDualVec a (i + 1)))
          (intCastVec (hjDualVec a i)) := by
        rw [finTwoDet_intCastVec, finTwoDet_hjDualVec_succ_swap]; norm_num
      have hxi : x ∈ planarTwoRayCone (intCastVec (hjDualVec a (i + 1)))
          (intCastVec (hjDualVec a i)) := by
        rw [mem_planarTwoRayCone_iff_det hdet_i]
        refine ⟨by simp only [f] at hfi1; linarith, ?_⟩
        rw [finTwoDet_swap]
        exact hfi
      exact Set.mem_iUnion₂.mpr ⟨_, ⟨⟨i, hi⟩, rfl⟩, hxi⟩

/-- The support of `dualResolutionFan n q` is the dual cone
`planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)])`. -/
@[simp]
theorem support_dualResolutionFan {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    (dualResolutionFan n q hq hqn hcop).support =
      (planarTwoRayCone (intCastVec ![0, 1]) (intCastVec ![(n : ℤ), (q : ℤ)]) :
        Set (Fin 2 → ℝ)) := by
  rw [(dualResolutionFan_isSubdivision hq hqn hcop).support_eq, Fan.support_ofCone]

/-- **Regularity of the dual triangulation fan**: every cone of `dualResolutionFan n q` is
regular (smooth). -/
theorem dualResolutionFan_isRegular {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) : (dualResolutionFan n q hq hqn hcop).IsRegular := by
  rw [dualResolutionFan, Fan.isRegular_ofCones_iff]
  rintro _ ⟨i, rfl⟩
  exact isRegularCone_planarTwoRayCone_of_det_eq_one (finTwoDet_hjDualVec_succ_swap _ i.1)

end DualRegularFan

/-! ### 4. Hilbert Basis Theorem and Embedding Dimension -/

section HilbertBasisTheorem

private lemma finTwoDet_nsmul_right (c : ℕ) (u v : Fin 2 → ℤ) :
    finTwoDet u (c • v) = (c : ℤ) * finTwoDet u v := by
  rw [← natCast_zsmul, finTwoDet_smul_right]

private lemma le_nat_comb {c₀ c₁ : ℕ} {b x₀ x₁ : ℤ} (hb : 0 ≤ b) (hc : 1 ≤ c₀ + c₁)
    (h₀ : b ≤ x₀) (h₁ : b ≤ x₁) : b ≤ (c₀ : ℤ) * x₀ + (c₁ : ℤ) * x₁ := by
  nlinarith

private lemma mem_dualMonoid_exists_adjacent_comb {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) {z : Fin 2 → ℤ}
    (hz : z ∈ planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)]) :
    ∃ i < (hjExpand n (n - q)).length + 1, ∃ c₀ c₁ : ℕ,
      z = c₀ • hjDualVec (hjExpand n (n - q)) i +
          c₁ • hjDualVec (hjExpand n (n - q)) (i + 1) := by
  set a := hjExpand n (n - q)
  set m := a.length + 1
  have hlast : hjDualVec a m = ![(n : ℤ), (q : ℤ)] := hjDualVec_last_eq hq hqn hcop
  obtain ⟨hz0, hz1⟩ := (mem_dualMonoid_iff (hq.trans hqn) z).mp hz
  let f : ℕ → ℤ := fun k ↦ -finTwoDet (hjDualVec a k) z
  have hf0 : 0 ≤ f 0 := by simp [f, finTwoDet_apply, hz0]
  have hfm : f m ≤ 0 := by
    simp only [f, hlast, finTwoDet_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  obtain ⟨i, hi, hfi, hfi1⟩ := exists_sign_change_of_le f (Nat.succ_pos _) hf0 hfm
  have hdet_i : finTwoDet (hjDualVec a (i + 1)) (hjDualVec a i) = 1 :=
    finTwoDet_hjDualVec_succ_swap a i
  have hcramer := finTwoDet_smul_eq (hjDualVec a (i + 1)) (hjDualVec a i) z
  rw [hdet_i, one_smul] at hcramer
  set d₀ : ℤ := finTwoDet (hjDualVec a (i + 1)) z
  set d₁ : ℤ := finTwoDet z (hjDualVec a i)
  have ha0 : 0 ≤ d₀ := by simp only [d₀, f] at hfi1 ⊢; omega
  have ha1 : 0 ≤ d₁ := by simp only [d₁, f] at hfi ⊢; rw [finTwoDet_swap]; omega
  have hd₀ : (d₀.toNat : ℤ) = d₀ := Int.toNat_of_nonneg ha0
  have hd₁ : (d₁.toNat : ℤ) = d₁ := Int.toNat_of_nonneg ha1
  refine ⟨i, hi, d₀.toNat, d₁.toNat, ?_⟩
  ext c
  have hcc := congrFun hcramer c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcc ⊢
  rw [nsmul_eq_mul, nsmul_eq_mul, hd₀, hd₁]
  linarith

private lemma hjDualVec_interior_sep_ge_two {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {k : ℕ}
    (hk0 : 0 < k) (hkm : k < a.length + 1) :
    let ψ : (Fin 2 → ℤ) → ℤ := fun z ↦ finTwoDet (hjDualVec a (k + 1) - hjDualVec a (k - 1)) z
    ψ (hjDualVec a k) = 2 ∧ ∀ j ≤ a.length + 1, 2 ≤ ψ (hjDualVec a j) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  intro ψ
  have hm_lt : m < a.length := by omega
  have hψ_eq : ∀ z, ψ z = finTwoDet (hjDualVec a (m + 2) - hjDualVec a m) z := fun z ↦ by
    simp [ψ]
  have hψ_sub : ∀ x y, ψ (x - y) = ψ x - ψ y := fun x y ↦ by
    rw [hψ_eq, hψ_eq, hψ_eq, sub_eq_add_neg x y, finTwoDet_add_right, finTwoDet_neg_right,
      ← sub_eq_add_neg]
  have hψ_smul : ∀ c x, ψ (c • x) = c * ψ x := fun c x ↦ finTwoDet_smul_right c _ x
  have hψ_k : ψ (hjDualVec a (m + 1)) = 2 := by
    rw [hψ_eq, sub_eq_add_neg, finTwoDet_add_left, finTwoDet_neg_left,
      finTwoDet_hjDualVec_succ_swap, finTwoDet_hjDualVec_succ]; norm_num
  have ham : 2 ≤ a.getD m 0 := by
    rw [list_getD_eq _ _ hm_lt]; exact ha _ (List.getElem_mem hm_lt)
  have hψ_kp1 : 2 ≤ ψ (hjDualVec a (m + 2)) := by
    rw [hψ_eq, sub_eq_add_neg, finTwoDet_add_left, finTwoDet_neg_left, finTwoDet_self, zero_add,
      finTwoDet_hjDualVec_add_two]; omega
  have hψ_km1 : 2 ≤ ψ (hjDualVec a m) := by
    rw [hψ_eq, sub_eq_add_neg, finTwoDet_add_left, finTwoDet_neg_left, finTwoDet_self,
      neg_zero, add_zero, finTwoDet_swap, finTwoDet_hjDualVec_add_two]; omega
  refine ⟨hψ_k, fun j hj ↦ ?_⟩
  rcases le_or_gt (m + 1) j with hkj | hjk
  · have hmono : ∀ t ≤ a.length - (m + 1),
        2 ≤ ψ (hjDualVec a (m + 1 + t)) ∧
          ψ (hjDualVec a (m + 1 + t)) ≤ ψ (hjDualVec a (m + 1 + t + 1)) := fun t ht ↦ by
      induction t with
      | zero => exact ⟨by simpa using hψ_k.ge, by simpa [hψ_k] using hψ_kp1⟩
      | succ t ih =>
        obtain ⟨h2t, hlet⟩ := ih (by omega)
        have hkt : m + 1 + t < a.length := by omega
        have h2a : 2 ≤ a.getD (m + 1 + t) 0 := ha _ (by
          rw [list_getD_eq _ _ hkt]; exact List.getElem_mem hkt)
        have hstep := congrArg ψ (hjDualVec_add_two a (m + 1 + t))
        rw [hψ_sub, hψ_smul] at hstep
        rw [show m + 1 + (t + 1) = m + 1 + t + 1 by omega]
        exact ⟨le_trans h2t hlet, by
          rw [show m + 1 + t + 1 + 1 = m + 1 + t + 2 by omega, hstep]; nlinarith⟩
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact hψ_k.ge
    · have ht := hmono (j - (m + 1) - 1) (by omega)
      rw [show m + 1 + (j - (m + 1) - 1) + 1 = j by omega] at ht
      exact le_trans ht.1 ht.2
  · have hmono : ∀ t ≤ m,
        2 ≤ ψ (hjDualVec a (m + 1 - t)) ∧
          ψ (hjDualVec a (m + 1 - t)) ≤ ψ (hjDualVec a (m - t)) := fun t ht ↦ by
      induction t with
      | zero => exact ⟨by simpa using hψ_k.ge, by simpa [hψ_k] using hψ_km1⟩
      | succ t ih =>
        obtain ⟨h2t, hlet⟩ := ih (by omega)
        have hidx : m - (t + 1) < a.length := by omega
        have h2a : 2 ≤ a.getD (m - (t + 1)) 0 := ha _ (by
          rw [list_getD_eq _ _ hidx]; exact List.getElem_mem hidx)
        have hstep := congrArg ψ (hjDualVec_add_two a (m - (t + 1)))
        rw [hψ_sub, hψ_smul, show m - (t + 1) + 2 = m + 1 - t by omega,
          show m - (t + 1) + 1 = m - t by omega] at hstep
        rw [show m + 1 - (t + 1) = m - t by omega]
        exact ⟨le_trans h2t hlet, by nlinarith⟩
    have ht := hmono (m - j) (by omega)
    rw [show m - (m - j) = j by omega] at ht
    exact le_trans ht.1 ht.2

private lemma hjDualVec_mem_dualMonoid {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) {k : ℕ} (hk : k ≤ (hjExpand n (n - q)).length + 1) :
    hjDualVec (hjExpand n (n - q)) k ∈ planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)] := by
  set a := hjExpand n (n - q)
  have ha : ∀ x ∈ a, 2 ≤ x := fun _ hx ↦
    two_le_of_mem_hjExpand (by omega) (by omega) (coprime_sub_right hqn.le hcop) hx
  rw [mem_dualMonoid_iff (hq.trans hqn)]
  refine ⟨hjDualVec_nonneg ha hk 0, ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [hjDualVec_last_eq hq hqn hcop]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have hanti := hjDualVec_dualDot_strictAnti hq hqn hcop hlt le_rfl
    rw [hjDualVec_last_eq hq hqn hcop] at hanti
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hanti
    linarith

private lemma hjDualVec_sep_comb_ge_two {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {k i : ℕ}
    (hk0 : 0 < k) (hkm : k < a.length + 1) (hi : i < a.length + 1) {c₀ c₁ : ℕ}
    (hc : 1 ≤ c₀ + c₁) :
    2 ≤ finTwoDet (hjDualVec a (k + 1) - hjDualVec a (k - 1))
      (c₀ • hjDualVec a i + c₁ • hjDualVec a (i + 1)) := by
  have hψge := (hjDualVec_interior_sep_ge_two ha hk0 hkm).2
  rw [finTwoDet_add_right, finTwoDet_nsmul_right, finTwoDet_nsmul_right]
  exact le_nat_comb (by omega) hc (hψge i (by omega)) (hψge (i + 1) (by omega))

private lemma hjDualVec_addIrreducible {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) {k : ℕ} (hkle : k ≤ (hjExpand n (n - q)).length + 1) :
    AddIrreducible (⟨hjDualVec (hjExpand n (n - q)) k,
      hjDualVec_mem_dualMonoid hq hqn hcop hkle⟩ :
        planarTwoRayMonoid ![0, 1] ![(n : ℤ), (q : ℤ)]) := by
  set a := hjExpand n (n - q)
  have ha : ∀ x ∈ a, 2 ≤ x := fun _ hx ↦
    two_le_of_mem_hjExpand (by omega) (by omega) (coprime_sub_right hqn.le hcop) hx
  have hu : ∀ c : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℤ) c := fun c ↦ by fin_cases c <;> simp
  have hv : ∀ c : Fin 2, 0 ≤ (![(n : ℤ), (q : ℤ)] : Fin 2 → ℤ) c := fun c ↦ by
    fin_cases c <;> simp
  let _ := subsingleton_addUnits_planarTwoRayMonoid_of_nonneg hu hv
  rw [addIrreducible_iff, isAddUnit_iff_eq_zero]
  have hwk_ne : hjDualVec a k ≠ 0 := fun h0 ↦ by
    have h1 := hjDualVec_snd_ge_one ha hkle; simp [h0] at h1
  refine ⟨fun h ↦ hwk_ne (congrArg Subtype.val h), fun x y hxy ↦ ?_⟩
  rw [isAddUnit_iff_eq_zero, isAddUnit_iff_eq_zero]
  by_contra! hne
  obtain ⟨hx0, hy0⟩ := hne
  have hsum : hjDualVec a k = x.1 + y.1 := congrArg Subtype.val hxy
  have hx_ne : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hy_ne : y.1 ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
  obtain ⟨ix, hix, cx0, cx1, hxeq⟩ := mem_dualMonoid_exists_adjacent_comb hq hqn hcop x.2
  obtain ⟨iy, hiy, cy0, cy1, hyeq⟩ := mem_dualMonoid_exists_adjacent_comb hq hqn hcop y.2
  change ix < a.length + 1 at hix
  change iy < a.length + 1 at hiy
  have hcx : 1 ≤ cx0 + cx1 := by
    by_contra h; have h0 : cx0 = 0 ∧ cx1 = 0 := by omega
    exact hx_ne (by simp [hxeq, h0.1, h0.2])
  have hcy : 1 ≤ cy0 + cy1 := by
    by_contra h; have h0 : cy0 = 0 ∧ cy1 = 0 := by omega
    exact hy_ne (by simp [hyeq, h0.1, h0.2])
  by_cases hk0 : k = 0
  · subst hk0
    have hge1 : ∀ {i : ℕ} {c₀ c₁ : ℕ} {w : Fin 2 → ℤ}, i < a.length + 1 → 1 ≤ c₀ + c₁ →
        w = c₀ • hjDualVec a i + c₁ • hjDualVec a (i + 1) → 1 ≤ w 1 := by
      intro i c₀ c₁ w hi hc hw
      rw [hw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
      exact le_nat_comb zero_le_one hc
        (hjDualVec_snd_ge_one ha (by omega)) (hjDualVec_snd_ge_one ha (by omega))
    have hx1 := hge1 hix hcx hxeq
    have hy1 := hge1 hiy hcy hyeq
    have h1 := congrFun hsum 1
    simp only [hjDualVec_zero, Pi.add_apply] at h1
    change (1 : ℤ) = x.1 1 + y.1 1 at h1
    omega
  · by_cases hklast : k = a.length + 1
    · subst hklast
      have hxL := ((mem_dualMonoid_iff (hq.trans hqn) x.1).mp x.2).2
      have hyL := ((mem_dualMonoid_iff (hq.trans hqn) y.1).mp y.2).2
      have hsum0 := congrFun hsum 0
      have hsum1 := congrFun hsum 1
      rw [hjDualVec_last_eq hq hqn hcop] at hsum0 hsum1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] at hsum0 hsum1
      have hsumL : (-(q : ℤ) * x.1 0 + (n : ℤ) * x.1 1) +
          (-(q : ℤ) * y.1 0 + (n : ℤ) * y.1 1) = 0 := by
        linear_combination -(q : ℤ) * hsum0.symm + (n : ℤ) * hsum1.symm
      have hLx0 : -(q : ℤ) * x.1 0 + (n : ℤ) * x.1 1 = 0 := by linarith
      have hLy0 : -(q : ℤ) * y.1 0 + (n : ℤ) * y.1 1 = 0 := by linarith
      have hcopZ : IsCoprime (n : ℤ) (q : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
      have hpos_of_zero_dot : ∀ w : Fin 2 → ℤ, w ≠ 0 → 0 ≤ w 0 →
          -(q : ℤ) * w 0 + (n : ℤ) * w 1 = 0 → (n : ℤ) ≤ w 0 := by
        intro w hw0 hge0 hdot0
        have hw0_pos : 0 < w 0 := by
          by_contra hle
          have h0 : w 0 = 0 := by omega
          rw [h0, mul_zero, zero_add] at hdot0
          have hn0 : (n : ℤ) ≠ 0 := by omega
          have h1' : w 1 = 0 := (mul_eq_zero.mp hdot0).resolve_left hn0
          exact hw0 (funext fun c ↦ by fin_cases c <;> assumption)
        exact Int.le_of_dvd hw0_pos (hcopZ.dvd_of_dvd_mul_left ⟨w 1, by linarith⟩)
      have hx_pos := hpos_of_zero_dot x.1 hx_ne
        ((mem_dualMonoid_iff (hq.trans hqn) x.1).mp x.2).1 hLx0
      have hy_pos := hpos_of_zero_dot y.1 hy_ne
        ((mem_dualMonoid_iff (hq.trans hqn) y.1).mp y.2).1 hLy0
      omega
    · have hk_lt : k < a.length + 1 := by omega
      have hψk : finTwoDet (hjDualVec a (k + 1) - hjDualVec a (k - 1)) (hjDualVec a k) = 2 :=
        (hjDualVec_interior_sep_ge_two ha (by omega : 0 < k) hk_lt).1
      have hψx := hxeq ▸ hjDualVec_sep_comb_ge_two ha (by omega) hk_lt hix hcx
      have hψy := hyeq ▸ hjDualVec_sep_comb_ge_two ha (by omega) hk_lt hiy hcy
      have hψsum : finTwoDet (hjDualVec a (k + 1) - hjDualVec a (k - 1)) (hjDualVec a k) =
          finTwoDet (hjDualVec a (k + 1) - hjDualVec a (k - 1)) x.1 +
            finTwoDet (hjDualVec a (k + 1) - hjDualVec a (k - 1)) y.1 := by
        rw [hsum]; exact finTwoDet_add_right _ x.1 y.1
      omega

/-- **Hilbert Basis Theorem for cyclic quotient cones**: for coprime `0 < q < n`, the Hilbert basis
`twoRayHilbertFinset ![0, 1] ![(n : ℤ), (q : ℤ)]` of the dual monoid `σ_{n,q}^∨ ∩ ℤ²` is
precisely the image of `Finset.range ((hjExpand n (n - q)).length + 2)` under
`hjDualVec (hjExpand n (n - q))`. -/
theorem hjDualVec_image_eq_twoRayHilbertFinset {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    (Finset.range ((hjExpand n (n - q)).length + 2)).image (hjDualVec (hjExpand n (n - q))) =
      twoRayHilbertFinset ![0, 1] ![(n : ℤ), (q : ℤ)] := by
  set a := hjExpand n (n - q)
  set u : Fin 2 → ℤ := ![0, 1]
  set v : Fin 2 → ℤ := ![(n : ℤ), (q : ℤ)]
  have hu : ∀ c : Fin 2, 0 ≤ u c := fun c ↦ by fin_cases c <;> simp [u]
  have hv : ∀ c : Fin 2, 0 ≤ v c := fun c ↦ by fin_cases c <;> simp [v]
  have hclosure : AddSubmonoid.closure
      (((Finset.range (a.length + 2)).image (hjDualVec a)) : Set (Fin 2 → ℤ)) =
      planarTwoRayMonoid u v := by
    refine le_antisymm (AddSubmonoid.closure_le.mpr ?_) fun z hz ↦ ?_
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      have hkle : k ≤ (hjExpand n (n - q)).length + 1 := by
        rw [Finset.mem_range] at hk; change k < (hjExpand n (n - q)).length + 2 at hk; omega
      exact hjDualVec_mem_dualMonoid hq hqn hcop hkle
    · obtain ⟨i, hi, c₀, c₁, rfl⟩ := mem_dualMonoid_exists_adjacent_comb hq hqn hcop hz
      change i < a.length + 1 at hi
      have hi0 : hjDualVec a i ∈
          (((Finset.range (a.length + 2)).image (hjDualVec a)) : Set (Fin 2 → ℤ)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
      have hi1 : hjDualVec a (i + 1) ∈
          (((Finset.range (a.length + 2)).image (hjDualVec a)) : Set (Fin 2 → ℤ)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩)
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure hi0) c₀)
        (nsmul_mem (AddSubmonoid.subset_closure hi1) c₁)
  refine Finset.Subset.antisymm ?_
    (Finset.coe_subset.mp (twoRayHilbertFinset_minimal hu hv hclosure))
  intro z hz
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  have hkle : k ≤ a.length + 1 := by rw [Finset.mem_range] at hk; omega
  change ((⟨hjDualVec a k, hjDualVec_mem_dualMonoid hq hqn hcop hkle⟩ :
    planarTwoRayMonoid u v) : Fin 2 → ℤ) ∈ twoRayHilbertFinset u v
  rw [mem_twoRayHilbertFinset_iff_addIrreducible hu hv]
  exact hjDualVec_addIrreducible hq hqn hcop hkle

/-- The cardinality of the Hilbert basis `twoRayHilbertFinset ![0, 1] ![(n : ℤ), (q : ℤ)]` is
`(hjExpand n (n - q)).length + 2`. -/
theorem card_twoRayHilbertFinset_cyclicQuotient {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    (twoRayHilbertFinset ![0, 1] ![(n : ℤ), (q : ℤ)]).card =
      (hjExpand n (n - q)).length + 2 := by
  have hp : 0 < n - q := by omega
  have hpn : n - q < n := by omega
  have hcop' : Nat.Coprime n (n - q) := coprime_sub_right hqn.le hcop
  have ha : ∀ x ∈ hjExpand n (n - q), 2 ≤ x :=
    fun _ hx ↦ two_le_of_mem_hjExpand hp hpn hcop' hx
  rw [← hjDualVec_image_eq_twoRayHilbertFinset hq hqn hcop, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd (congrFun hij 0) (ne_of_lt (hjDualVec_fst_strictMono ha hlt (by omega)))
    · exact heq
    · exact absurd (congrFun hij 0).symm (ne_of_lt (hjDualVec_fst_strictMono ha hgt (by omega)))

/-- **Embedding dimension formula**: for coprime `0 < q < n`, the cardinality of the Hilbert basis
of `σ_{n,q}^∨ ∩ ℤ²` equals `3 + ∑ (bᵢ - 2)` over the primal expansion `hjExpand n q`. -/
theorem card_twoRayHilbertFinset_cyclicQuotient_eq_sum {n q : ℕ} (hq : 0 < q) (hqn : q < n)
    (hcop : Nat.Coprime n q) :
    ((twoRayHilbertFinset ![0, 1] ![(n : ℤ), (q : ℤ)]).card : ℤ) =
      3 + ((hjExpand n q).map (· - 2)).sum := by
  rw [card_twoRayHilbertFinset_cyclicQuotient hq hqn hcop,
    hjExpand_dual_sum_sub_two hq hqn hcop]
  push_cast
  ring

end HilbertBasisTheorem

/-! ### 5. Concrete Verified Witnesses -/

section Witnesses

/-- Witness `(n, q) = (2, 1)`: the Hilbert basis of the dual monoid `σ_{2,1}^∨ ∩ ℤ²` is
`{(0, 1), (1, 1), (2, 1)}` of cardinality `3`. -/
theorem twoRayHilbertFinset_two_one :
    twoRayHilbertFinset ![0, 1] ![2, 1] = {![0, 1], ![1, 1], ![2, 1]} := by
  have h := hjDualVec_image_eq_twoRayHilbertFinset (n := 2) (q := 1)
    (by decide) (by decide) (by decide)
  norm_num [hjExpand_two_one] at h
  rw [← h]
  decide

/-- Active non-vacuity witness for `dualResolutionFan` on `(n, q) = (2, 1)`: the dual fan is a
regular subdivision of `Fan.ofCone stdIntLattice2 (isToricCone_cyclicQuotientDualCone ...)`. -/
private theorem dualResolutionFan_two_one_witness :
    let Ψ := dualResolutionFan 2 1 (by decide) (by decide) (by decide)
    Ψ.IsRegular ∧
      Ψ.IsSubdivision
        (Fan.ofCone stdIntLattice2
          (isToricCone_cyclicQuotientDualCone (n := 2) (by decide) 1)) :=
  ⟨dualResolutionFan_isRegular (by decide) (by decide) (by decide),
    dualResolutionFan_isSubdivision (by decide) (by decide) (by decide)⟩

/-- Witness `(n, q) = (18, 11)`: the Hilbert basis of `σ_{18,11}^∨ ∩ ℤ²` consists of the `6`
vectors `(0, 1), (1, 1), (3, 2), (8, 5), (13, 8), (18, 11)`. -/
theorem twoRayHilbertFinset_eighteen_eleven :
    twoRayHilbertFinset ![0, 1] ![18, 11] =
      {![0, 1], ![1, 1], ![3, 2], ![8, 5], ![13, 8], ![18, 11]} := by
  have h := hjDualVec_image_eq_twoRayHilbertFinset (n := 18) (q := 11)
    (by decide) (by decide) (by decide)
  norm_num [hjExpand_eighteen_eleven.2] at h
  rw [← h]
  decide

/-- Witness `(n, q) = (18, 11)`: the Hilbert basis has cardinality `6` and the minimal resolution
skip-one determinant sum equals `2 + 3 + 4 = 9`. -/
theorem cyclicQuotient_eighteen_eleven_invariants :
    (twoRayHilbertFinset ![0, 1] ![18, 11]).card = 6 ∧
      (∑ i : Fin (hjExpand 18 11).length,
        finTwoDet (hjPrimalVec (hjExpand 18 11) i.1) (hjPrimalVec (hjExpand 18 11) (i.1 + 2))) =
        9 := by
  refine ⟨?_, ?_⟩
  · have h := card_twoRayHilbertFinset_cyclicQuotient (n := 18) (q := 11)
      (by decide) (by decide) (by decide)
    norm_num [hjExpand_eighteen_eleven.2] at h
    exact h
  · rw [minimalResolutionFan_sum_det_skip, hjExpand_eighteen_eleven.1]
    decide

end Witnesses

end PaperLib.CyclicQuotient
