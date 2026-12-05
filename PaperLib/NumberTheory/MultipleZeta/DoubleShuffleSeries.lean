module

public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

import Mathlib.Algebra.Algebra.Rat

/-!
# Completed Noncommutative Word Power Series and Weight-Graded Shuffle/Stuffle Algebras

This module provides foundational algebra for Racinet's double shuffle theory on the
two-letter alphabet `HoffmanLetter` ($\{x, y\}$) and positive integer indices
`List ℕ+`:

1. `PaperLib.MultipleZeta.WordPowerSeries` and `PaperLib.MultipleZeta.DoubleShuffleSeries`:
   completed noncommutative formal power series $R\langle\langle A\rangle\rangle$ under the
   concatenation Cauchy product, with formal inverse `invSeries`, formal exponential `expSeries`,
   functorial base change `mapAlgHom`, and projection `projY`.
2. `PaperLib.MultipleZeta.ShuffleAlgebra` and `PaperLib.MultipleZeta.StuffleAlgebra`: the
   commutative shuffle algebra $(\mathbb{Q}\langle x, y\rangle, \shuffle)$ (with genuine
   `GradedAlgebra` weight grading `shuffleWeight`) and the commutative harmonic stuffle algebra
   $(\mathbb{Q}\langle\mathcal{Y}\rangle, *)$.

## Main definitions

- `PaperLib.MultipleZeta.WordPowerSeries`, `PaperLib.MultipleZeta.DoubleShuffleSeries`: completed
  noncommutative formal power series with `Ring`, `Algebra`, `ofWord`, `mapAlgHom`, `invSeries`,
  `expSeries`.
- `PaperLib.MultipleZeta.wordWeightY`, `PaperLib.MultipleZeta.letterYToX`,
  `PaperLib.MultipleZeta.wordYToX`: index weights and the encoding
  $y_{k_1}\cdots y_{k_d} \mapsto x^{k_1-1}y\cdots x^{k_d-1}y$.
- `PaperLib.MultipleZeta.ShuffleAlgebra`, `PaperLib.MultipleZeta.ShuffleAlgebra.shuffleWeight`,
  `PaperLib.MultipleZeta.ShuffleAlgebra.instGradedAlgebraShuffleWeight`: commutative weight-graded
  shuffle algebra.
- `PaperLib.MultipleZeta.StuffleAlgebra`: commutative harmonic stuffle algebra.
- `PaperLib.MultipleZeta.projY`: completed projection
  $R\langle\langle x, y\rangle\rangle \to R\langle\langle\mathcal{Y}\rangle\rangle$.

## Main results

- `PaperLib.MultipleZeta.WordPowerSeries.mul_invSeries_self`,
  `PaperLib.MultipleZeta.WordPowerSeries.invSeries_mul_self`,
  `PaperLib.MultipleZeta.WordPowerSeries.invSeries_eq_of_mul_eq_one`,
  `PaperLib.MultipleZeta.WordPowerSeries.invSeries_mul`: two-sided formal concatenation inverse
  laws and uniqueness.
- `PaperLib.MultipleZeta.WordPowerSeries.coeff_pow_eq_zero_of_lt`,
  `PaperLib.MultipleZeta.WordPowerSeries.mapAlgHom_invSeries`,
  `PaperLib.MultipleZeta.WordPowerSeries.mapAlgHom_expSeries`: degree vanishing and functoriality
  of formal inverse and exponential.
- `PaperLib.MultipleZeta.ShuffleAlgebra.instCommRing`,
  `PaperLib.MultipleZeta.ShuffleAlgebra.instGradedAlgebraShuffleWeight`,
  `PaperLib.MultipleZeta.StuffleAlgebra.instCommRing`,
  `PaperLib.MultipleZeta.StuffleAlgebra.toHoffman_injective`,
  `PaperLib.MultipleZeta.StuffleAlgebra.toHoffman_mul`: commutative algebra structures and Hoffman
  embedding.
- `PaperLib.MultipleZeta.projY_one`, `PaperLib.MultipleZeta.mapAlgHom_projY`: unitality and
  functoriality of $\Pi_{\mathcal{Y}}$.

Subsection `\label{sec:mz_ds_series}`:
- Definition `\label{def:mz_ds_series_nc}` and Theorem `\label{thm:mz_ds_series_inv_exp}`:
  `PaperLib.MultipleZeta.WordPowerSeries`, `PaperLib.MultipleZeta.WordPowerSeries.invSeries`,
  `PaperLib.MultipleZeta.WordPowerSeries.expSeries`, `PaperLib.MultipleZeta.DoubleShuffleSeries`,
  `PaperLib.MultipleZeta.WordPowerSeries.mul_invSeries_self`,
  `PaperLib.MultipleZeta.WordPowerSeries.invSeries_mul_self`.
- Definition `\label{def:mz_ds_series_shuffle_stuffle}` and Proposition
  `\label{prop:mz_ds_series_shuffle_stuffle_props}`: `PaperLib.MultipleZeta.wordWeightY`,
  `PaperLib.MultipleZeta.wordYToX`, `PaperLib.MultipleZeta.ShuffleAlgebra`,
  `PaperLib.MultipleZeta.ShuffleAlgebra.shuffleWeight`,
  `PaperLib.MultipleZeta.ShuffleAlgebra.instGradedAlgebraShuffleWeight`,
  `PaperLib.MultipleZeta.StuffleAlgebra`, `PaperLib.MultipleZeta.StuffleAlgebra.toHoffman`.
- Proposition `\label{prop:mz_ds_series_proj_y}`: `PaperLib.MultipleZeta.projY`,
  `PaperLib.MultipleZeta.projY_one`, `PaperLib.MultipleZeta.mapAlgHom_projY`.

## References

- G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ. Math.
  Inst. Hautes Études Sci. 95 (2002), 185–231, `doi:10.1007/s102400200004`.
- K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compos. Math. 142 (2006), no. 2, 307–338, `doi:10.1112/s0010437x0500182x`.
- M. E. Hoffman, *The algebra of multiple harmonic series*, J. Algebra 194 (1997), no. 2,
  477–495, `doi:10.1006/jabr.1997.7127`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9781107326019`.
- M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  American Mathematical Society, 2010, `doi:10.1090/crmm/029`.

## Tags

multiple zeta values, noncommutative power series, shuffle algebra, stuffle algebra, graded algebra
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

/-! ### Section 1: Completed Noncommutative Formal Power Series -/

section GenericNCSeries

/-- Completed noncommutative formal power series $R\langle\langle A\rangle\rangle$ over an
alphabet `A` with coefficients in `R`, equipped with the concatenation Cauchy product. -/
structure WordPowerSeries (A R : Type*) where
  /-- Coefficient of a word `w : List A`. -/
  coeff : List A → R

namespace WordPowerSeries

variable {A R : Type*}

@[ext]
lemma ext {F G : WordPowerSeries A R} (h : ∀ w : List A, F.coeff w = G.coeff w) : F = G := by
  cases F; cases G; simp only [mk.injEq]; exact funext h

/-- Zero power series. -/
instance instZero [Zero R] : Zero (WordPowerSeries A R) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Addition of power series. -/
instance instAdd [Add R] : Add (WordPowerSeries A R) :=
  ⟨fun F G ↦ ⟨fun w ↦ F.coeff w + G.coeff w⟩⟩

/-- Negation of power series. -/
instance instNeg [Neg R] : Neg (WordPowerSeries A R) := ⟨fun F ↦ ⟨fun w ↦ -F.coeff w⟩⟩

/-- Subtraction of power series. -/
instance instSub [Sub R] : Sub (WordPowerSeries A R) :=
  ⟨fun F G ↦ ⟨fun w ↦ F.coeff w - G.coeff w⟩⟩

/-- Scalar multiplication on power series. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (WordPowerSeries A R) :=
  ⟨fun c F ↦ ⟨fun w ↦ c • F.coeff w⟩⟩

/-- Multiplicative identity supported on the empty word `[]`. -/
instance instOne [Zero R] [One R] : One (WordPowerSeries A R) :=
  ⟨⟨fun w ↦ if w = [] then 1 else 0⟩⟩

/-- Concatenation Cauchy product on `WordPowerSeries A R`. -/
instance instMul [AddCommMonoid R] [Mul R] : Mul (WordPowerSeries A R) :=
  ⟨fun F G ↦ ⟨fun w ↦ ∑ i : Fin (w.length + 1), F.coeff (w.take i) * G.coeff (w.drop i)⟩⟩

@[simp] lemma coeff_zero [Zero R] (w : List A) : (0 : WordPowerSeries A R).coeff w = 0 := rfl

@[simp] lemma coeff_add [Add R] (F G : WordPowerSeries A R) (w : List A) :
    (F + G).coeff w = F.coeff w + G.coeff w := rfl

@[simp] lemma coeff_neg [Neg R] (F : WordPowerSeries A R) (w : List A) :
    (-F).coeff w = -F.coeff w := rfl

@[simp] lemma coeff_sub [Sub R] (F G : WordPowerSeries A R) (w : List A) :
    (F - G).coeff w = F.coeff w - G.coeff w := rfl

@[simp] lemma coeff_smul {S : Type*} [SMul S R] (c : S) (F : WordPowerSeries A R) (w : List A) :
    (c • F).coeff w = c • F.coeff w := rfl

@[simp] lemma coeff_one [Zero R] [One R] (w : List A) :
    (1 : WordPowerSeries A R).coeff w = if w = [] then 1 else 0 := rfl

lemma coeff_one_nil [Zero R] [One R] : (1 : WordPowerSeries A R).coeff [] = 1 := rfl

lemma coeff_one_of_ne_nil [Zero R] [One R] {w : List A} (hw : w ≠ []) :
    (1 : WordPowerSeries A R).coeff w = 0 := by simp [hw]

lemma coeff_mul [AddCommMonoid R] [Mul R] (F G : WordPowerSeries A R) (w : List A) :
    (F * G).coeff w =
      ∑ i : Fin (w.length + 1), F.coeff (w.take i) * G.coeff (w.drop i) := rfl

@[simp] lemma coeff_mul_nil [AddCommMonoid R] [Mul R] (F G : WordPowerSeries A R) :
    (F * G).coeff [] = F.coeff [] * G.coeff [] := by simp [coeff_mul]

/-- Additive commutative monoid structure on `WordPowerSeries A R`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (WordPowerSeries A R) where
  add_assoc F G H := ext fun w ↦ add_assoc (F.coeff w) (G.coeff w) (H.coeff w)
  zero_add F := ext fun w ↦ zero_add (F.coeff w)
  add_zero F := ext fun w ↦ add_zero (F.coeff w)
  nsmul n F := n • F
  nsmul_zero F := ext fun w ↦ zero_smul ℕ (F.coeff w)
  nsmul_succ n F := ext fun w ↦ succ_nsmul (F.coeff w) n
  add_comm F G := ext fun w ↦ add_comm (F.coeff w) (G.coeff w)

/-- Additive commutative group structure on `WordPowerSeries A R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (WordPowerSeries A R) where
  __ := instAddCommMonoid
  zsmul n F := n • F
  zsmul_zero' F := ext fun w ↦ zero_smul ℤ (F.coeff w)
  zsmul_succ' n F := ext fun w ↦ SubNegMonoid.zsmul_succ' n (F.coeff w)
  zsmul_neg' n F := ext fun w ↦ SubNegMonoid.zsmul_neg' n (F.coeff w)
  neg_add_cancel F := ext fun w ↦ neg_add_cancel (F.coeff w)
  sub_eq_add_neg F G := ext fun w ↦ sub_eq_add_neg (F.coeff w) (G.coeff w)

@[simp]
lemma coeff_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → WordPowerSeries A R)
    (w : List A) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w :=
  map_sum (⟨⟨fun F ↦ F.coeff w, rfl⟩, fun _ _ ↦ rfl⟩ : WordPowerSeries A R →+ R) f s

/-- Semiring structure on `WordPowerSeries A R`. -/
instance instSemiring [Semiring R] : Semiring (WordPowerSeries A R) where
  __ := instAddCommMonoid
  left_distrib F G H := ext fun w ↦ by
    simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib F G H := ext fun w ↦ by
    simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul F := ext fun w ↦ by simp [coeff_mul]
  mul_zero F := ext fun w ↦ by simp [coeff_mul]
  one_mul F := ext fun w ↦ by
    rw [coeff_mul, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have htake : w.take i ≠ [] := by
        rw [Ne, List.take_eq_nil_iff, not_or]
        refine ⟨Fin.val_ne_zero_iff.mpr hi, fun hw ↦ Fin.val_ne_zero_iff.mpr hi
          (Nat.le_zero.mp (List.length_eq_zero_iff.mpr hw ▸ Fin.is_le i))⟩
      simp [htake]
    · simp
  mul_one F := ext fun w ↦ by
    rw [coeff_mul, Finset.sum_eq_single (Fin.last w.length)]
    · simp
    · intro i _ hi
      have hdrop : w.drop i ≠ [] := by
        rw [Ne, List.drop_eq_nil_iff]
        have hlt : (i : ℕ) < w.length :=
          Nat.lt_of_le_of_ne (Fin.is_le i) (Fin.val_ne_iff.mpr hi)
        omega
      simp [hdrop]
    · simp
  mul_assoc F G H := ext fun w ↦ by
    have hcons : ∀ (P Q : WordPowerSeries A R) (a : A) (u : List A),
        (P * Q).coeff (a :: u) =
          P.coeff [] * Q.coeff (a :: u) + (⟨fun v ↦ P.coeff (a :: v)⟩ * Q).coeff u := fun _ _ _ _ ↦
      by rw [coeff_mul, Fin.sum_univ_succ]; rfl
    induction w generalizing F with
    | nil => simp [mul_assoc]
    | cons a w ih =>
      let F' : WordPowerSeries A R := ⟨fun u ↦ F.coeff (a :: u)⟩
      rw [hcons, hcons, hcons G H a w, coeff_mul_nil, mul_add, mul_assoc, ← ih F', add_assoc]
      congr 1
      rw [coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hcons, add_mul, mul_assoc]

/-- Ring structure on `WordPowerSeries A R`. -/
instance instRing [Ring R] : Ring (WordPowerSeries A R) where
  __ := instSemiring
  __ := instAddCommGroup

/-- Module structure on `WordPowerSeries A R`. -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (WordPowerSeries A R) where
  one_smul F := ext fun w ↦ one_smul S (F.coeff w)
  mul_smul c₁ c₂ F := ext fun w ↦ mul_smul c₁ c₂ (F.coeff w)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c F G := ext fun w ↦ smul_add c (F.coeff w) (G.coeff w)
  add_smul c₁ c₂ F := ext fun w ↦ add_smul c₁ c₂ (F.coeff w)
  zero_smul F := ext fun w ↦ zero_smul S (F.coeff w)

/-- Scalar tower instance on `WordPowerSeries A R`. -/
instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMul S₁ R] [SMul S₂ R]
    [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (WordPowerSeries A R) where
  smul_assoc c₁ c₂ F := ext fun w ↦ smul_assoc c₁ c₂ (F.coeff w)

/-- Algebra structure on `WordPowerSeries A R`. -/
instance instAlgebra {S : Type*} [CommSemiring S] [Semiring R] [Algebra S R] :
    Algebra S (WordPowerSeries A R) :=
  Algebra.ofModule
    (fun c F G ↦ ext fun w ↦ by
      simp only [coeff_mul, coeff_smul, Algebra.smul_mul_assoc, Finset.smul_sum])
    (fun c F G ↦ ext fun w ↦ by
      simp only [coeff_mul, coeff_smul, Algebra.mul_smul_comm, Finset.smul_sum])

/-- `WordPowerSeries A R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (WordPowerSeries A R) := by
  obtain ⟨r₁, r₂, h⟩ := exists_pair_ne R
  exact ⟨⟨⟨fun _ ↦ r₁⟩, ⟨fun _ ↦ r₂⟩, fun heq ↦ h (congrArg (fun F ↦ F.coeff []) heq)⟩⟩

@[simp]
lemma coeff_algebraMap {S : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    (c : S) (w : List A) :
    (algebraMap S (WordPowerSeries A R) c).coeff w =
      if w = [] then algebraMap S R c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]
  split_ifs <;> simp [Algebra.smul_def]

/-- Basis power series supported on a single word `w : List A`. -/
@[expose] noncomputable def ofWord [Zero R] [One R] (w : List A) : WordPowerSeries A R where
  coeff u := by classical exact if u = w then 1 else 0

@[simp]
lemma coeff_ofWord [Zero R] [One R] (w u : List A) [Decidable (u = w)] :
    (ofWord w : WordPowerSeries A R).coeff u = if u = w then 1 else 0 := by
  classical dsimp [ofWord]; split_ifs <;> rfl

lemma coeff_ofWord_self [Zero R] [One R] (w : List A) :
    (ofWord w : WordPowerSeries A R).coeff w = 1 := by classical simp

lemma coeff_ofWord_of_ne [Zero R] [One R] {w u : List A} (h : u ≠ w) :
    (ofWord w : WordPowerSeries A R).coeff u = 0 := by classical simp [h]

@[simp]
lemma ofWord_nil [Zero R] [One R] : (ofWord ([] : List A) : WordPowerSeries A R) = 1 := by
  ext u; simp

@[simp]
lemma ofWord_mul_ofWord [Semiring R] (u v : List A) :
    (ofWord u : WordPowerSeries A R) * ofWord v = ofWord (u ++ v) := by
  classical
  ext w; rw [coeff_mul, coeff_ofWord]
  by_cases hw : w = u ++ v
  · subst hw
    have hlt : u.length < (u ++ v).length + 1 := by simp
    rw [Finset.sum_eq_single ⟨u.length, hlt⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ u.length := Fin.val_ne_iff.mpr hi
      have htake : (u ++ v).take i ≠ u := fun h ↦ by
        have hl := congrArg List.length h; simp only [List.length_take] at hl; omega
      simp [htake]
    · simp
  · simp only [hw, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : w.take i = u
    · have h2 : w.drop i ≠ v := fun h2 ↦ hw (by rw [← List.take_append_drop i w, h1, h2])
      simp [h1, h2]
    · simp [h1]

/-- If $F(\emptyset) = 0$, then $(F^n \mid w) = 0$ whenever $|w| < n$. -/
theorem coeff_pow_eq_zero_of_lt [Semiring R] {F : WordPowerSeries A R}
    (hF : F.coeff [] = 0) :
    ∀ {n : ℕ} {w : List A}, w.length < n → (F ^ n).coeff w = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : ℕ) = w.length
    · have hdrop : w.drop i = [] := by simp [hi]
      rw [hdrop, hF, mul_zero]
    · have hlt : (w.take i).length < n := by
        rw [List.length_take, Nat.min_eq_left (Fin.is_le i)]; have := Fin.is_le i; omega
      rw [coeff_pow_eq_zero_of_lt hF hlt, zero_mul]

/-- Functorial base change along an algebra homomorphism `f : R₁ →ₐ[S] R₂`. -/
@[expose] def mapAlgHom {S R₁ R₂ : Type*} [CommSemiring S] [Semiring R₁] [Algebra S R₁]
    [Semiring R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) :
    WordPowerSeries A R₁ →ₐ[S] WordPowerSeries A R₂ where
  toFun F := ⟨fun w ↦ f (F.coeff w)⟩
  map_one' := by ext w; simp only [coeff_one]; split_ifs <;> simp
  map_mul' F G := by ext w; simp [coeff_mul, map_sum, map_mul]
  map_zero' := by ext w; simp
  map_add' F G := by ext w; simp
  commutes' s := by ext w; simp only [coeff_algebraMap]; split_ifs <;> simp [f.commutes]

@[simp] lemma coeff_mapAlgHom {S R₁ R₂ : Type*} [CommSemiring S] [Semiring R₁] [Algebra S R₁]
    [Semiring R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) (F : WordPowerSeries A R₁) (w : List A) :
    (mapAlgHom f F).coeff w = f (F.coeff w) := rfl

@[simp] lemma mapAlgHom_id {S R₁ : Type*} [CommSemiring S] [Semiring R₁] [Algebra S R₁] :
    mapAlgHom (A := A) (AlgHom.id S R₁) = AlgHom.id S (WordPowerSeries A R₁) := by ext F w; rfl

lemma mapAlgHom_comp {S R₁ R₂ R₃ : Type*} [CommSemiring S] [Semiring R₁] [Algebra S R₁]
    [Semiring R₂] [Algebra S R₂] [Semiring R₃] [Algebra S R₃]
    (g : R₂ →ₐ[S] R₃) (f : R₁ →ₐ[S] R₂) :
    mapAlgHom (A := A) (g.comp f) = (mapAlgHom g).comp (mapAlgHom f) := by ext F w; rfl

private lemma one_sub_mul_sum_range_pow {S : Type*} [Ring S] (x : S) (n : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range (n + 1), x ^ k) = 1 - x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]

private lemma sum_range_pow_mul_one_sub {S : Type*} [Ring S] (x : S) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), x ^ k) * (1 - x) = 1 - x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ, sub_add_sub_cancel]

/-- Formal concatenation inverse $G^{-1} = \sum_{k \ge 0} (1 - G)^k$ (exact when $G(\emptyset)=1$).
-/
def invSeries [Ring R] (G : WordPowerSeries A R) : WordPowerSeries A R where
  coeff w := ∑ k ∈ Finset.range (w.length + 1), ((1 - G) ^ k).coeff w

lemma coeff_invSeries [Ring R] (G : WordPowerSeries A R) (w : List A) :
    (invSeries G).coeff w = ∑ k ∈ Finset.range (w.length + 1), ((1 - G) ^ k).coeff w := by rfl

@[simp] lemma invSeries_coeff_nil [Ring R] (G : WordPowerSeries A R) :
    (invSeries G).coeff [] = 1 := by simp [coeff_invSeries]

private lemma coeff_invSeries_eq_sum_range_of_le [Ring R] {G : WordPowerSeries A R}
    (hG : G.coeff [] = 1) {v : List A} {N : ℕ} (hN : v.length ≤ N) :
    (invSeries G).coeff v = ∑ k ∈ Finset.range (N + 1), ((1 - G) ^ k).coeff v := by
  rw [coeff_invSeries]
  have h1G : (1 - G).coeff [] = 0 := by simp [hG]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  exact coeff_pow_eq_zero_of_lt h1G (by omega)

/-- Right concatenation inverse law for series with constant term `1`. -/
theorem mul_invSeries_self [Ring R] {G : WordPowerSeries A R} (hG : G.coeff [] = 1) :
    G * invSeries G = 1 := by
  ext w
  let S : WordPowerSeries A R := ∑ k ∈ Finset.range (w.length + 1), (1 - G) ^ k
  have h1G : (1 - G).coeff [] = 0 := by simp [hG]
  have hmul : (G * invSeries G).coeff w = ((1 - (1 - G)) * S).coeff w := by
    rw [sub_sub_cancel, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdrop : (w.drop i).length ≤ w.length := by rw [List.length_drop]; omega
    rw [coeff_invSeries_eq_sum_range_of_le hG hdrop, coeff_sum]
  rw [hmul, one_sub_mul_sum_range_pow, coeff_sub,
    coeff_pow_eq_zero_of_lt h1G (Nat.lt_succ_self _), sub_zero]

/-- Left concatenation inverse law for series with constant term `1`. -/
theorem invSeries_mul_self [Ring R] {G : WordPowerSeries A R} (hG : G.coeff [] = 1) :
    invSeries G * G = 1 := by
  ext w
  let S : WordPowerSeries A R := ∑ k ∈ Finset.range (w.length + 1), (1 - G) ^ k
  have h1G : (1 - G).coeff [] = 0 := by simp [hG]
  have hmul : (invSeries G * G).coeff w = (S * (1 - (1 - G))).coeff w := by
    rw [sub_sub_cancel, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htake : (w.take i).length ≤ w.length := List.length_take_le' _ _
    rw [coeff_invSeries_eq_sum_range_of_le hG htake, coeff_sum]
  rw [hmul, sum_range_pow_mul_one_sub, coeff_sub,
    coeff_pow_eq_zero_of_lt h1G (Nat.lt_succ_self _), sub_zero]

/-- Uniqueness of the formal concatenation inverse. -/
theorem invSeries_eq_of_mul_eq_one [Ring R] {G H : WordPowerSeries A R}
    (hG : G.coeff [] = 1) (hGH : G * H = 1) : invSeries G = H := by
  calc invSeries G = invSeries G * (G * H) := by rw [hGH, mul_one]
    _ = (invSeries G * G) * H := (mul_assoc _ _ _).symm
    _ = H := by rw [invSeries_mul_self hG, one_mul]

@[simp] lemma invSeries_one [Ring R] : invSeries (1 : WordPowerSeries A R) = 1 :=
  invSeries_eq_of_mul_eq_one coeff_one_nil (mul_one 1)

/-- Anti-multiplicativity of `invSeries`. -/
theorem invSeries_mul [Ring R] {F G : WordPowerSeries A R}
    (hF : F.coeff [] = 1) (hG : G.coeff [] = 1) :
    invSeries (F * G) = invSeries G * invSeries F := by
  have hFG : (F * G).coeff [] = 1 := by simp [hF, hG]
  refine invSeries_eq_of_mul_eq_one hFG ?_
  calc (F * G) * (invSeries G * invSeries F)
      = F * (G * invSeries G) * invSeries F := by simp [mul_assoc]
    _ = 1 := by rw [mul_invSeries_self hG, mul_one, mul_invSeries_self hF]

@[simp] lemma mapAlgHom_invSeries {S R₁ R₂ : Type*} [CommSemiring S] [Ring R₁] [Algebra S R₁]
    [Ring R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) (G : WordPowerSeries A R₁) :
    mapAlgHom f (invSeries G) = invSeries (mapAlgHom f G) := by
  ext w; simp only [coeff_mapAlgHom, coeff_invSeries, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← coeff_mapAlgHom, map_pow, map_sub, map_one]

/-- Formal exponential $\exp(F) = \sum_{n \ge 0} \frac{1}{n!} F^n$ over a $\mathbb{Q}$-algebra. -/
noncomputable def expSeries [CommRing R] [Algebra ℚ R] (F : WordPowerSeries A R) :
    WordPowerSeries A R where
  coeff w := ∑ n ∈ Finset.range (w.length + 1), (n.factorial : ℚ)⁻¹ • (F ^ n).coeff w

@[simp] lemma coeff_expSeries [CommRing R] [Algebra ℚ R] (F : WordPowerSeries A R) (w : List A) :
    (expSeries F).coeff w =
      ∑ n ∈ Finset.range (w.length + 1), (n.factorial : ℚ)⁻¹ • (F ^ n).coeff w := by rfl

lemma expSeries_coeff_nil [CommRing R] [Algebra ℚ R] (F : WordPowerSeries A R) :
    (expSeries F).coeff [] = 1 := by simp

@[simp] lemma expSeries_zero [CommRing R] [Algebra ℚ R] :
    expSeries (0 : WordPowerSeries A R) = 1 := by
  ext w; rw [coeff_expSeries, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; rcases n with _ | n; · contradiction
    · simp [zero_pow (Nat.succ_ne_zero n)]
  · simp

@[simp] lemma mapAlgHom_expSeries {S R₁ R₂ : Type*} [CommSemiring S] [CommRing R₁] [Algebra S R₁]
    [Algebra ℚ R₁] [CommRing R₂] [Algebra S R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[S] R₂)
    (F : WordPowerSeries A R₁) :
    mapAlgHom f (expSeries F) = expSeries (mapAlgHom f F) := by
  ext w; simp only [coeff_mapAlgHom, coeff_expSeries, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change f.toRingHom (algebraMap ℚ R₁ _) * f ((F ^ n).coeff w) = _
  rw [RingHom.map_rat_algebraMap, ← coeff_mapAlgHom, map_pow]

end WordPowerSeries

/-- Completed noncommutative formal power series $R\langle\langle x, y\rangle\rangle$ over
`MultipleZeta.HoffmanLetter`. -/
abbrev DoubleShuffleSeries (R : Type*) : Type _ := WordPowerSeries HoffmanLetter R

end GenericNCSeries

/-! ### Section 2: Commutative Shuffle and Stuffle Algebras and Weight Grading -/

section ShuffleAndStuffleAlgebras

/-- Commutative shuffle algebra $(\mathbb{Q}\langle x, y\rangle, \shuffle)$ on `List HoffmanLetter`,
represented as a nominal wrapper around `List HoffmanLetter →₀ ℚ`. -/
structure ShuffleAlgebra where
  /-- Construct an element from a finitely supported function on words. -/
  ofFinsupp ::
  /-- Underlying finitely supported function on `List HoffmanLetter`. -/
  toFinsupp : List HoffmanLetter →₀ ℚ

/-- Commutative stuffle algebra $(\mathbb{Q}\langle\mathcal{Y}\rangle, *)$ on `List ℕ+`,
represented as a nominal wrapper around `List ℕ+ →₀ ℚ`. -/
structure StuffleAlgebra where
  /-- Construct an element from a finitely supported function on positive-integer words. -/
  ofFinsupp ::
  /-- Underlying finitely supported function on `List ℕ+`. -/
  toFinsupp : List ℕ+ →₀ ℚ

/-- Weight of a word in `List ℕ+`, equal to the sum of its positive entries. -/
@[expose] def wordWeightY (u : List ℕ+) : ℕ := (u.map PNat.val).sum

@[simp] lemma wordWeightY_nil : wordWeightY [] = 0 := rfl

@[simp] lemma wordWeightY_cons (k : ℕ+) (u : List ℕ+) :
    wordWeightY (k :: u) = k.val + wordWeightY u := rfl

@[simp] lemma wordWeightY_append (u v : List ℕ+) :
    wordWeightY (u ++ v) = wordWeightY u + wordWeightY v := by simp [wordWeightY]

@[simp] lemma wordWeightY_replicate (n : ℕ) (k : ℕ+) :
    wordWeightY (List.replicate n k) = n * k.val := by simp [wordWeightY]

/-- Map a positive integer $k \in \mathbb{N}_+$ to the word $x^{k-1} y \in \{x, y\}^*$. -/
@[expose] def letterYToX (k : ℕ+) : List HoffmanLetter :=
  List.replicate ((k : ℕ) - 1) .x ++ [.y]

/-- Map a positive integer index $[k_1, \dots, k_d]$ to $x^{k_1-1} y \cdots x^{k_d-1} y$. -/
@[expose] def wordYToX (u : List ℕ+) : List HoffmanLetter := u.flatMap letterYToX

@[simp] lemma wordYToX_nil : wordYToX [] = [] := rfl

@[simp] lemma wordYToX_cons (k : ℕ+) (u : List ℕ+) :
    wordYToX (k :: u) = List.replicate ((k : ℕ) - 1) .x ++ (.y :: wordYToX u) := by
  simp [wordYToX, letterYToX]

@[simp] lemma wordYToX_append (u v : List ℕ+) :
    wordYToX (u ++ v) = wordYToX u ++ wordYToX v := List.flatMap_append

@[simp] lemma length_wordYToX (u : List ℕ+) : (wordYToX u).length = wordWeightY u := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    simp only [wordYToX_cons, List.length_append, List.length_replicate, List.length_cons, ih,
      wordWeightY_cons]
    have := k.pos; omega

lemma length_mem_listShuffle {u v w : List HoffmanLetter} (hw : w ∈ listShuffle u v) :
    w.length = u.length + v.length := by
  induction u generalizing v w with
  | nil => simp only [listShuffle_nil_left, List.mem_singleton] at hw; simp [hw]
  | cons a u ihu =>
    induction v generalizing w with
    | nil => simp only [listShuffle_nil_right, List.mem_singleton] at hw; simp [hw]
    | cons b v ihv =>
      simp only [listShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have := ihu hz; simp only [List.length_cons] at this ⊢; omega
      · have := ihv hz; simp only [List.length_cons] at this ⊢; omega

lemma wordWeightY_mem_indexStuffle {u v w : List ℕ+} (hw : w ∈ indexStuffle u v) :
    wordWeightY w = wordWeightY u + wordWeightY v := by
  induction u generalizing v w with
  | nil => simp only [indexStuffle_nil_left, List.mem_singleton] at hw; simp [hw]
  | cons a u ihu =>
    induction v generalizing w with
    | nil => simp only [indexStuffle_nil_right, List.mem_singleton] at hw; simp [hw]
    | cons b v ihv =>
      simp only [indexStuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · have := ihu hz; simp only [wordWeightY_cons] at this ⊢; omega
      · have := ihv hz; simp only [wordWeightY_cons] at this ⊢; omega
      · have := ihu hz; simp only [wordWeightY_cons, PNat.add_coe] at this ⊢; omega

namespace ShuffleAlgebra

@[ext]
lemma ext {x y : ShuffleAlgebra} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

/-- Coefficient of a word `w` in `x : ShuffleAlgebra`. -/
@[expose] def coeff (x : ShuffleAlgebra) (w : List HoffmanLetter) : ℚ := x.toFinsupp w

/-- Finite support of `x : ShuffleAlgebra`. -/
@[expose] def support (x : ShuffleAlgebra) : Finset (List HoffmanLetter) := x.toFinsupp.support

/-- Basis element corresponding to a word `w : List HoffmanLetter`. -/
@[expose] noncomputable def ofWord (w : List HoffmanLetter) : ShuffleAlgebra :=
  ofFinsupp (Finsupp.single w 1)

/-- Zero element of `ShuffleAlgebra`. -/
instance instZero : Zero ShuffleAlgebra := ⟨ofFinsupp 0⟩

/-- Multiplicative identity of `ShuffleAlgebra` (the empty word). -/
noncomputable instance instOne : One ShuffleAlgebra := ⟨ofWord []⟩

/-- Scalar multiplication on `ShuffleAlgebra`. -/
noncomputable instance instSMul {S : Type*} [SMulZeroClass S ℚ] :
    SMul S ShuffleAlgebra :=
  ⟨fun c x ↦ ofFinsupp (c • x.toFinsupp)⟩

/-- Additive commutative group structure on `ShuffleAlgebra`. -/
noncomputable instance instAddCommGroup : AddCommGroup ShuffleAlgebra where
  add x y := ofFinsupp (x.toFinsupp + y.toFinsupp)
  neg x := ofFinsupp (-x.toFinsupp)
  sub x y := ofFinsupp (x.toFinsupp - y.toFinsupp)
  add_assoc x y z := ext (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := ext (zero_add x.toFinsupp)
  add_zero x := ext (add_zero x.toFinsupp)
  nsmul n x := n • x
  nsmul_zero x := ext (zero_smul ℕ x.toFinsupp)
  nsmul_succ n x := ext (succ_nsmul x.toFinsupp n)
  zsmul n x := n • x
  zsmul_zero' x := ext (zero_smul ℤ x.toFinsupp)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := ext (neg_add_cancel x.toFinsupp)
  add_comm x y := ext (add_comm x.toFinsupp y.toFinsupp)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toFinsupp y.toFinsupp)

/-- `ℚ`-module structure on `ShuffleAlgebra`. -/
noncomputable instance instModule : Module ℚ ShuffleAlgebra where
  one_smul x := ext (one_smul ℚ x.toFinsupp)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.toFinsupp)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.toFinsupp y.toFinsupp)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.toFinsupp)
  zero_smul x := ext (zero_smul ℚ x.toFinsupp)

@[simp] lemma toFinsupp_ofFinsupp (f : List HoffmanLetter →₀ ℚ) :
    (ofFinsupp f).toFinsupp = f := rfl

@[simp] lemma toFinsupp_zero : (0 : ShuffleAlgebra).toFinsupp = 0 := rfl

@[simp] lemma toFinsupp_add (x y : ShuffleAlgebra) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] lemma toFinsupp_smul (c : ℚ) (x : ShuffleAlgebra) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

@[simp] lemma toFinsupp_ofWord (w : List HoffmanLetter) :
    (ofWord w).toFinsupp = Finsupp.single w 1 := rfl

@[simp] lemma ofWord_nil : ofWord [] = 1 := rfl

@[simp] lemma coeff_zero (w : List HoffmanLetter) : (0 : ShuffleAlgebra).coeff w = 0 := rfl

@[simp] lemma coeff_add (x y : ShuffleAlgebra) (w : List HoffmanLetter) :
    (x + y).coeff w = x.coeff w + y.coeff w := rfl

@[simp] lemma coeff_smul (c : ℚ) (x : ShuffleAlgebra) (w : List HoffmanLetter) :
    (c • x).coeff w = c * x.coeff w := rfl

@[simp] lemma coeff_ofWord (u w : List HoffmanLetter) :
    (ofWord u).coeff w = if u = w then 1 else 0 := Finsupp.single_apply

@[simp] lemma mem_support_iff (x : ShuffleAlgebra) (w : List HoffmanLetter) :
    w ∈ x.support ↔ x.coeff w ≠ 0 := Finsupp.mem_support_iff

/-- Linear equivalence between `ShuffleAlgebra` and `HoffmanAlgebra`. -/
noncomputable def toHoffmanEquiv : ShuffleAlgebra ≃ₗ[ℚ] HoffmanAlgebra where
  toFun x := (MonoidAlgebra.coeffLinearEquiv ℚ).symm (x.toFinsupp.mapDomain FreeMonoid.ofList)
  invFun h := ofFinsupp (h.coeff.mapDomain FreeMonoid.toList)
  left_inv x := ext (by
    change (x.toFinsupp.mapDomain FreeMonoid.ofList).mapDomain FreeMonoid.toList = x.toFinsupp
    rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id)
  right_inv h := by
    apply (MonoidAlgebra.coeffLinearEquiv ℚ).injective
    change (h.coeff.mapDomain FreeMonoid.toList).mapDomain FreeMonoid.ofList = h.coeff
    rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
  map_add' x y := by
    apply (MonoidAlgebra.coeffLinearEquiv ℚ).injective; simp [Finsupp.mapDomain_add]
  map_smul' c x := by
    apply (MonoidAlgebra.coeffLinearEquiv ℚ).injective; simp [Finsupp.mapDomain_smul]

@[simp] lemma toHoffmanEquiv_ofWord (w : List HoffmanLetter) :
    toHoffmanEquiv (ofWord w) = MonoidAlgebra.single (FreeMonoid.ofList w) 1 := by
  apply (MonoidAlgebra.coeffLinearEquiv ℚ).injective
  simp only [toHoffmanEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, toFinsupp_ofWord, Finsupp.mapDomain_single]
  exact (MonoidAlgebra.coeff_single (FreeMonoid.ofList w) (1 : ℚ)).symm

@[simp] lemma toHoffmanEquiv_one : toHoffmanEquiv 1 = (1 : HoffmanAlgebra) :=
  toHoffmanEquiv_ofWord []

/-- Shuffle multiplication on `ShuffleAlgebra`, transferred from `MultipleZeta.hoffmanShuffle`. -/
noncomputable instance instMul : Mul ShuffleAlgebra :=
  ⟨fun x y ↦ toHoffmanEquiv.symm (hoffmanShuffle (toHoffmanEquiv x) (toHoffmanEquiv y))⟩

@[simp] lemma toHoffmanEquiv_mul (x y : ShuffleAlgebra) :
    toHoffmanEquiv (x * y) = hoffmanShuffle (toHoffmanEquiv x) (toHoffmanEquiv y) :=
  toHoffmanEquiv.apply_symm_apply _

/-- Genuine commutative ring structure on `ShuffleAlgebra` with the shuffle product. -/
noncomputable instance instCommRing : CommRing ShuffleAlgebra where
  left_distrib x y z := toHoffmanEquiv.injective (by simp [map_add])
  right_distrib x y z := toHoffmanEquiv.injective (by simp [map_add])
  zero_mul x := toHoffmanEquiv.injective (by simp)
  mul_zero x := toHoffmanEquiv.injective (by simp)
  mul_assoc x y z := toHoffmanEquiv.injective (by simp [hoffmanShuffle_assoc])
  one_mul x := toHoffmanEquiv.injective (by simp)
  mul_one x := toHoffmanEquiv.injective (by simp)
  mul_comm x y := toHoffmanEquiv.injective (by simp [hoffmanShuffle_comm])

/-- Genuine `ℚ`-algebra structure on `ShuffleAlgebra`. -/
noncomputable instance instAlgebra : Algebra ℚ ShuffleAlgebra :=
  Algebra.ofModule
    (fun c x y ↦ toHoffmanEquiv.injective (by simp))
    (fun c x y ↦ toHoffmanEquiv.injective (by simp))

lemma ofWord_mul_ofWord (u v : List HoffmanLetter) :
    ofWord u * ofWord v = ((listShuffle u v).map ofWord).sum := by
  apply toHoffmanEquiv.injective
  rw [toHoffmanEquiv_mul, toHoffmanEquiv_ofWord, toHoffmanEquiv_ofWord, hoffmanShuffle_single,
    mul_one, one_smul, wordShuffle_def, map_list_sum, List.map_map, List.map_map]
  congr 1; apply List.map_congr_left; intro w _; simp

/-- Universal linear extension out of `ShuffleAlgebra`. -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List HoffmanLetter → M) : ShuffleAlgebra →ₗ[ℚ] M where
  toFun x := Finsupp.linearCombination ℚ f x.toFinsupp
  map_add' x y := map_add (Finsupp.linearCombination ℚ f) x.toFinsupp y.toFinsupp
  map_smul' r x := map_smul (Finsupp.linearCombination ℚ f) r x.toFinsupp

@[simp] lemma liftLinear_ofWord {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List HoffmanLetter → M) (w : List HoffmanLetter) :
    liftLinear f (ofWord w) = f w := by
  change Finsupp.linearCombination ℚ f (Finsupp.single w (1 : ℚ)) = f w
  rw [Finsupp.linearCombination_single, one_smul]

lemma eq_sum_support (x : ShuffleAlgebra) : x = ∑ w ∈ x.support, x.coeff w • ofWord w := by
  apply ext
  have hadd : ∀ s : Finset (List HoffmanLetter),
      (∑ u ∈ s, x.coeff u • ofWord u).toFinsupp =
        ∑ u ∈ s, (x.coeff u • ofWord u).toFinsupp := fun s ↦
    map_sum (⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ : ShuffleAlgebra →+ (List HoffmanLetter →₀ ℚ)) _ s
  rw [hadd]
  have h2 : ∑ u ∈ x.support, (x.coeff u • ofWord u).toFinsupp =
      ∑ u ∈ x.toFinsupp.support, Finsupp.single u (x.toFinsupp u) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [toFinsupp_smul, toFinsupp_ofWord, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
  rw [h2]; exact (Finsupp.sum_single x.toFinsupp).symm

lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : ShuffleAlgebra →ₗ[ℚ] M} (h : ∀ w : List HoffmanLetter, f (ofWord w) = g (ofWord w)) :
    f = g := by
  ext x; rw [eq_sum_support x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, map_smul, h w]

lemma algHom_ext {R : Type*} [Semiring R] [Algebra ℚ R] {f g : ShuffleAlgebra →ₐ[ℚ] R}
    (h : ∀ w : List HoffmanLetter, f (ofWord w) = g (ofWord w)) : f = g := by
  have hl : f.toLinearMap = g.toLinearMap := linearMap_ext h
  ext x; exact LinearMap.congr_fun hl x

/-- The weight-$n$ subspace of `ShuffleAlgebra`, spanned by words of length $n$. -/
@[expose] noncomputable def shuffleWeight (n : ℕ) : Submodule ℚ ShuffleAlgebra where
  carrier := { x | ∀ w ∈ x.support, w.length = n }
  add_mem' {x y} hx hy w hw := by
    rw [mem_support_iff, coeff_add] at hw
    by_cases h1 : x.coeff w = 0
    · rw [h1, zero_add] at hw; exact hy w ((mem_support_iff y w).mpr hw)
    · exact hx w ((mem_support_iff x w).mpr h1)
  zero_mem' w hw := by rw [mem_support_iff, coeff_zero] at hw; exact absurd rfl hw
  smul_mem' c x hx w hw := by
    rw [mem_support_iff, coeff_smul] at hw
    exact hx w ((mem_support_iff x w).mpr (right_ne_zero_of_mul hw))

lemma mem_shuffleWeight_iff (n : ℕ) (x : ShuffleAlgebra) :
    x ∈ shuffleWeight n ↔ ∀ w ∈ x.support, w.length = n := Iff.rfl

lemma ofWord_mem_shuffleWeight (w : List HoffmanLetter) :
    ofWord w ∈ shuffleWeight w.length := by
  intro u hu; rw [mem_support_iff, coeff_ofWord] at hu
  split_ifs at hu with h
  · exact h ▸ rfl
  · exact absurd rfl hu

private lemma mem_support_list_sum_ofWord {L : List (List HoffmanLetter)} {w : List HoffmanLetter}
    (hw : w ∈ (L.map ofWord).sum.support) : w ∈ L := by
  induction L with
  | nil => simp at hw
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, mem_support_iff, coeff_add] at hw
    by_cases ha : (ofWord a).coeff w = 0
    · rw [ha, zero_add] at hw; exact List.mem_cons_of_mem a (ih ((mem_support_iff _ w).mpr hw))
    · rw [coeff_ofWord] at ha; split_ifs at ha with h
      · exact h ▸ List.mem_cons_self
      · exact absurd rfl ha

/-- `shuffleWeight` is a graded monoid on `ShuffleAlgebra`. -/
instance instGradedMonoidShuffleWeight : SetLike.GradedMonoid shuffleWeight where
  one_mem := ofWord_mem_shuffleWeight []
  mul_mem {m n} x y hx hy := by
    rw [eq_sum_support x, eq_sum_support y, Finset.sum_mul]
    refine (shuffleWeight (m + n)).sum_mem fun u hu ↦ ?_
    rw [Finset.mul_sum]
    refine (shuffleWeight (m + n)).sum_mem fun v hv ↦ ?_
    rw [smul_mul_smul_comm]
    refine (shuffleWeight (m + n)).smul_mem _ fun w hw ↦ ?_
    rw [ofWord_mul_ofWord] at hw
    rw [length_mem_listShuffle (mem_support_list_sum_ofWord hw), hx u hu, hy v hv]

/-- Weight-grading decomposition of `ShuffleAlgebra` into `DirectSum ℕ (fun n ↦ shuffleWeight n)`.
-/
noncomputable def shuffleDecompose :
    ShuffleAlgebra →ₗ[ℚ] DirectSum ℕ (fun n ↦ shuffleWeight n) :=
  liftLinear fun w ↦ DirectSum.of (fun n ↦ ↥(shuffleWeight n)) w.length
    ⟨ofWord w, ofWord_mem_shuffleWeight w⟩

@[simp] lemma shuffleDecompose_ofWord (w : List HoffmanLetter) :
    shuffleDecompose (ofWord w) =
      DirectSum.of (fun n ↦ ↥(shuffleWeight n)) w.length
        ⟨ofWord w, ofWord_mem_shuffleWeight w⟩ :=
  liftLinear_ofWord _ w

/-- Genuine internal `GradedAlgebra` weight grading on `ShuffleAlgebra`. -/
noncomputable instance instGradedAlgebraShuffleWeight : GradedAlgebra shuffleWeight where
  decompose' x := shuffleDecompose x
  left_inv x := by
    have h : (DirectSum.coeLinearMap shuffleWeight).comp shuffleDecompose = LinearMap.id :=
      linearMap_ext fun w ↦ by simp
    exact LinearMap.congr_fun h x
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => simp
    | of n y =>
      rcases y with ⟨y, hy⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change shuffleDecompose y = DirectSum.of (fun n ↦ ↥(shuffleWeight n)) n ⟨y, hy⟩
      conv_lhs => rw [eq_sum_support y]
      rw [map_sum]
      have h1 : ∑ w ∈ y.support, shuffleDecompose (y.coeff w • ofWord w) =
          ∑ w ∈ y.support.attach, DirectSum.of (fun n ↦ ↥(shuffleWeight n)) n
            ⟨y.coeff w.1 • ofWord w.1, (shuffleWeight n).smul_mem _
              (hy w.1 w.2 ▸ ofWord_mem_shuffleWeight w.1)⟩ := by
        rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_smul, shuffleDecompose_ofWord, ← DirectSum.of_smul]
        have hlen : w.1.length = n := hy w.1 w.2
        cases hlen; rfl
      rw [h1, ← map_sum]
      congr 1; apply Subtype.ext; rw [Submodule.coe_sum]
      change (∑ w ∈ y.support.attach, y.coeff w.1 • ofWord w.1) = y
      rw [Finset.sum_attach (f := fun w ↦ y.coeff w • ofWord w)]
      exact (eq_sum_support y).symm
    | add a b ha hb => simp only [map_add, ha, hb]

end ShuffleAlgebra

namespace StuffleAlgebra

@[ext]
lemma ext {x y : StuffleAlgebra} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

/-- Coefficient of a word `u : List ℕ+` in `x : StuffleAlgebra`. -/
@[expose] def coeff (x : StuffleAlgebra) (u : List ℕ+) : ℚ := x.toFinsupp u

/-- Finite support of `x : StuffleAlgebra`. -/
@[expose] def support (x : StuffleAlgebra) : Finset (List ℕ+) := x.toFinsupp.support

/-- Basis element corresponding to `u : List ℕ+`. -/
@[expose] noncomputable def ofWord (u : List ℕ+) : StuffleAlgebra :=
  ofFinsupp (Finsupp.single u 1)

/-- Zero element of `StuffleAlgebra`. -/
instance instZero : Zero StuffleAlgebra := ⟨ofFinsupp 0⟩

/-- Multiplicative identity of `StuffleAlgebra` (the empty index). -/
noncomputable instance instOne : One StuffleAlgebra := ⟨ofWord []⟩

/-- Scalar multiplication on `StuffleAlgebra`. -/
noncomputable instance instSMul {S : Type*} [SMulZeroClass S ℚ] :
    SMul S StuffleAlgebra :=
  ⟨fun c x ↦ ofFinsupp (c • x.toFinsupp)⟩

/-- Additive commutative group structure on `StuffleAlgebra`. -/
noncomputable instance instAddCommGroup : AddCommGroup StuffleAlgebra where
  add x y := ofFinsupp (x.toFinsupp + y.toFinsupp)
  neg x := ofFinsupp (-x.toFinsupp)
  sub x y := ofFinsupp (x.toFinsupp - y.toFinsupp)
  add_assoc x y z := ext (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := ext (zero_add x.toFinsupp)
  add_zero x := ext (add_zero x.toFinsupp)
  nsmul n x := n • x
  nsmul_zero x := ext (zero_smul ℕ x.toFinsupp)
  nsmul_succ n x := ext (succ_nsmul x.toFinsupp n)
  zsmul n x := n • x
  zsmul_zero' x := ext (zero_smul ℤ x.toFinsupp)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := ext (neg_add_cancel x.toFinsupp)
  add_comm x y := ext (add_comm x.toFinsupp y.toFinsupp)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toFinsupp y.toFinsupp)

/-- `ℚ`-module structure on `StuffleAlgebra`. -/
noncomputable instance instModule : Module ℚ StuffleAlgebra where
  one_smul x := ext (one_smul ℚ x.toFinsupp)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.toFinsupp)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.toFinsupp y.toFinsupp)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.toFinsupp)
  zero_smul x := ext (zero_smul ℚ x.toFinsupp)

@[simp] lemma toFinsupp_ofWord (u : List ℕ+) : (ofWord u).toFinsupp = Finsupp.single u 1 := rfl

@[simp] lemma ofWord_nil : ofWord [] = 1 := rfl

@[simp] lemma coeff_ofWord (u v : List ℕ+) :
    (ofWord u).coeff v = if u = v then 1 else 0 := Finsupp.single_apply

@[simp] lemma mem_support_iff (x : StuffleAlgebra) (u : List ℕ+) :
    u ∈ x.support ↔ x.coeff u ≠ 0 := Finsupp.mem_support_iff

/-- Universal linear extension out of `StuffleAlgebra`. -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module ℚ M] (f : List ℕ+ → M) :
    StuffleAlgebra →ₗ[ℚ] M where
  toFun x := Finsupp.linearCombination ℚ f x.toFinsupp
  map_add' x y := map_add (Finsupp.linearCombination ℚ f) x.toFinsupp y.toFinsupp
  map_smul' r x := map_smul (Finsupp.linearCombination ℚ f) r x.toFinsupp

@[simp] lemma liftLinear_ofWord {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : List ℕ+ → M) (u : List ℕ+) : liftLinear f (ofWord u) = f u := by
  change Finsupp.linearCombination ℚ f (Finsupp.single u (1 : ℚ)) = f u
  rw [Finsupp.linearCombination_single, one_smul]

lemma eq_sum_support (x : StuffleAlgebra) : x = ∑ u ∈ x.support, x.coeff u • ofWord u := by
  apply ext
  have hadd : ∀ s : Finset (List ℕ+),
      (∑ v ∈ s, x.coeff v • ofWord v).toFinsupp = ∑ v ∈ s, (x.coeff v • ofWord v).toFinsupp :=
    fun s ↦ map_sum (⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩ : StuffleAlgebra →+ (List ℕ+ →₀ ℚ)) _ s
  rw [hadd]
  have h2 : ∑ v ∈ x.support, (x.coeff v • ofWord v).toFinsupp =
      ∑ v ∈ x.toFinsupp.support, Finsupp.single v (x.toFinsupp v) :=
    Finset.sum_congr rfl fun v _ ↦ by
      change (x.coeff v • Finsupp.single v (1 : ℚ)) = Finsupp.single v (x.toFinsupp v)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]; rfl
  rw [h2]; exact (Finsupp.sum_single x.toFinsupp).symm

lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℚ M]
    {f g : StuffleAlgebra →ₗ[ℚ] M} (h : ∀ u : List ℕ+, f (ofWord u) = g (ofWord u)) : f = g := by
  ext x; rw [eq_sum_support x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, map_smul, h u]

/-- Linear embedding `StuffleAlgebra →ₗ[ℚ] HoffmanAlgebra` sending $y_{k_1}\cdots y_{k_d}$ to
`hoffmanPosIndexEquiv u`. -/
noncomputable def toHoffman : StuffleAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  liftLinear fun u ↦ MonoidAlgebra.single (hoffmanPosIndexEquiv u).1 1

@[simp] lemma toHoffman_ofWord (u : List ℕ+) :
    toHoffman (ofWord u) = MonoidAlgebra.single (hoffmanPosIndexEquiv u).1 1 :=
  liftLinear_ofWord _ u

lemma toHoffman_mem_hoffmanOne (x : StuffleAlgebra) : toHoffman x ∈ HoffmanOne := by
  rw [eq_sum_support x, map_sum]
  refine HoffmanOne.sum_mem fun u _ ↦ ?_
  rw [map_smul, toHoffman_ofWord]
  exact HoffmanOne.smul_mem _ (single_mem_hoffmanOne (hoffmanPosIndexEquiv u).2 1)

lemma toHoffman_injective : Function.Injective toHoffman := by
  let ret : HoffmanAlgebra →ₗ[ℚ] StuffleAlgebra :=
    hoffmanLinearLift fun w ↦
      if hw : IsHoffmanOneWord w then ofWord (hoffmanPosIndexEquiv.symm ⟨w, hw⟩) else 0
  have hleft : ret.comp toHoffman = LinearMap.id :=
    linearMap_ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toHoffman_ofWord, ret,
        hoffmanLinearLift_single, one_smul]
      rw [dite_eq_left (hoffmanPosIndexEquiv u).2]
      exact congrArg ofWord (hoffmanPosIndexEquiv.symm_apply_apply u)
  exact Function.LeftInverse.injective (g := ret) fun x ↦ LinearMap.congr_fun hleft x

/-- Harmonic stuffle multiplication on `StuffleAlgebra`. -/
noncomputable def mulLinear : StuffleAlgebra →ₗ[ℚ] StuffleAlgebra →ₗ[ℚ] StuffleAlgebra :=
  liftLinear fun u ↦ liftLinear fun v ↦ ((indexStuffle u v).map ofWord).sum

/-- Stuffle multiplication on `StuffleAlgebra`. -/
noncomputable instance instMul : Mul StuffleAlgebra := ⟨fun x y ↦ mulLinear x y⟩

lemma ofWord_mul_ofWord (u v : List ℕ+) :
    ofWord u * ofWord v = ((indexStuffle u v).map ofWord).sum := by
  change mulLinear (ofWord u) (ofWord v) = _
  rw [mulLinear, liftLinear_ofWord, liftLinear_ofWord]

lemma toHoffman_mul (x y : StuffleAlgebra) :
    toHoffman (x * y) = hoffmanStuffle (toHoffman x) (toHoffman y) := by
  have h : (mulLinear.compr₂ toHoffman) =
      ((hoffmanStuffle.compl₂ toHoffman).comp toHoffman) :=
    linearMap_ext fun u ↦ linearMap_ext fun v ↦ by
      change toHoffman (ofWord u * ofWord v) =
        hoffmanStuffle (toHoffman (ofWord u)) (toHoffman (ofWord v))
      rw [ofWord_mul_ofWord, toHoffman_ofWord, toHoffman_ofWord, hoffmanStuffle_single,
        mul_one, one_smul, wordStuffle_of_isHoffmanOneWord (hoffmanPosIndexEquiv u).2
          (hoffmanPosIndexEquiv v).2,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, map_list_sum, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro w _; simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Genuine commutative ring structure on `StuffleAlgebra` with the harmonic stuffle product. -/
noncomputable instance instCommRing : CommRing StuffleAlgebra where
  left_distrib x y z := map_add (mulLinear x) y z
  right_distrib x y z := LinearMap.add_apply (mulLinear x) (mulLinear y) z ▸
    congrArg (fun f ↦ f z) (map_add mulLinear x y)
  zero_mul x := congrArg (fun f ↦ f x) (map_zero mulLinear)
  mul_zero x := map_zero (mulLinear x)
  mul_assoc x y z := toHoffman_injective (by simp [toHoffman_mul, hoffmanStuffle_assoc])
  one_mul x := toHoffman_injective (by
    rw [toHoffman_mul, ← ofWord_nil, toHoffman_ofWord]
    exact hoffmanStuffle_one_left (toHoffman_mem_hoffmanOne x))
  mul_one x := toHoffman_injective (by
    rw [toHoffman_mul, ← ofWord_nil, toHoffman_ofWord]
    exact hoffmanStuffle_one_right (toHoffman_mem_hoffmanOne x))
  mul_comm x y := toHoffman_injective (by simp [toHoffman_mul, hoffmanStuffle_comm])

/-- Genuine `ℚ`-algebra structure on `StuffleAlgebra`. -/
noncomputable instance instAlgebra : Algebra ℚ StuffleAlgebra :=
  Algebra.ofModule
    (fun c x y ↦ congrArg (fun f ↦ f y) (map_smul mulLinear c x))
    (fun c x y ↦ map_smul (mulLinear x) c y)

end StuffleAlgebra

end ShuffleAndStuffleAlgebras

/-! ### Section 3: Projection $\Pi_{\mathcal{Y}}$ -/

section ProjYSection

variable {R : Type*} [CommRing R]

/-- The completed projection $\Pi_{\mathcal{Y}} : R\langle\langle x, y\rangle\rangle \to
R\langle\langle \mathcal{Y}\rangle\rangle$ sending $x^{k_1-1}y\cdots x^{k_d-1}y \mapsto
y_{k_1}\cdots y_{k_d}$ and killing words ending in $x$. -/
@[expose] def projY : DoubleShuffleSeries R →ₗ[R] WordPowerSeries ℕ+ R where
  toFun Φ := ⟨fun u ↦ Φ.coeff (wordYToX u)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coeff_projY (Φ : DoubleShuffleSeries R) (u : List ℕ+) :
    (projY Φ).coeff u = Φ.coeff (wordYToX u) := rfl

private lemma wordYToX_eq_nil_iff (u : List ℕ+) : wordYToX u = [] ↔ u = [] := by
  cases u with | nil => simp | cons k u => simp [wordYToX_cons]

@[simp] lemma projY_one : projY (1 : DoubleShuffleSeries R) = 1 := by
  ext u; simp [wordYToX_eq_nil_iff]

@[simp] lemma mapAlgHom_projY {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (Φ : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (projY Φ) = projY (WordPowerSeries.mapAlgHom f Φ) := rfl

end ProjYSection

end PaperLib.MultipleZeta
