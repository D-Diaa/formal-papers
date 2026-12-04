module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Coarse Regularized Jacquet–Rallis Relative Trace Formula Foundations

Algebraic and polynomial-truncation foundations of the coarse regularized Jacquet–Rallis
relative trace formula of Zydor and Beuzart-Plessis–Chaudouard–Zydor over concrete matrices,
multivariate and univariate polynomials, general linear and unitary groups, and unramified
Satake parameters in arbitrary rank:

1. **Parabolic Root-Cone Truncation and Constant-Term Extraction**: Positive Weyl chamber and
   obtuse root-cone characteristic operators $\widehat{\tau}_P(H - T)$, the Langlands–Arthur
   alternating parabolic sum identity on the Boolean Levi lattice, multivariate polynomiality
   in sufficiently regular chamber parameters $T$, and unique constant-term extraction at $T = 0$.
2. **Coarse Satake Equivalence and Hecke Multiplier Separation**: Unramified Satake reciprocal
   characteristic polynomials, power-sum Hecke eigenvalues, Weyl-orbit classification without
   supercuspidal support restrictions, multiplicativity under isobaric parabolic induction, and
   Lagrange and Vandermonde multiplier isolation of individual coarse spectral classes.
3. **Jacquet–Rallis Block Invariants and Coarse Orbital Transfer**: Block projections and cyclic
   Krylov pairings for $\mathrm{GL}_n \hookrightarrow \mathrm{GL}_{n+1}$ and Hermitian unitary
   pairs, invariance under $\mathrm{GL}_n$-conjugation and matrix transposition, regular diagonal
   orbital reconstruction, and coarse relative trace matching across all coarse spectral classes.
4. **Higher-Rank Realizations and Sharpness**: Concrete rank-$2$ and rank-$3$ realizations for
   every structure together with sharpness theorems demonstrating necessity of deep-chamber
   infinitude, asymptotic polynomiality, Satake distinctness, and orbital transfer matching.

## References

* M. Zydor (2020), *Les formules des traces relatives de Jacquet–Rallis grossières*,
  J. Reine Angew. Math. 762, 195–259, Theorem 0.1.
* R. Beuzart-Plessis, P.-H. Chaudouard, and M. Zydor (2022), *The global Gan–Gross–Prasad
  conjecture for unitary groups: the endoscopic case*, Publ. Math. Inst. Hautes Études Sci. 135,
  183–336, Theorem 1.2.1.
-/

@[expose] public section

namespace NumberTheory.Automorphic.ZydorTruncatedTrace

/-! ### 1. Parabolic Root-Cone Truncation and Polynomial Constant-Term Extraction -/

/-- Strict positivity of every simple-coroot coordinate $T_i > 0$ in $\mathfrak{a}_0^+$. -/
def IsPositiveChamber {r : ℕ} (T : Fin r → ℝ) : Prop :=
  ∀ i : Fin r, 0 < T i
/-- Strict obtuse-cone dominance $T_i < H_i$ on every simple root index $i \notin J$. -/
def IsDominantShift {r : ℕ} (J : Finset (Fin r)) (H T : Fin r → ℝ) : Prop :=
  ∀ i : Fin r, i ∉ J → T i < H i
/-- Characteristic function $\widehat{\tau}_J(H - T) \in \{0, 1\} \subseteq \mathbb{R}$ of the
shifted obtuse root cone associated with the standard parabolic subset $J$. -/
noncomputable def obtuseConeChar {r : ℕ} (J : Finset (Fin r)) (H T : Fin r → ℝ) : ℝ :=
  @ite ℝ (IsDominantShift J H T) (Classical.propDecidable _) 1 0
/-- Alternating relative coroot-dimension sign $(-1)^{|J^c|}$ attached to a parabolic subset $J$. -/
def parabolicSign {r : ℕ} (J : Finset (Fin r)) : ℝ :=
  (-1 : ℝ) ^ (Jᶜ : Finset (Fin r)).card
/-- Characteristic function $F^G(H, T) \in \{0, 1\} \subseteq \mathbb{R}$ of the truncated compact
chamber region $\{H \in \mathbb{R}^r \mid \forall i,\, H_i \le T_i\}$. -/
noncomputable def compactSiegelChar {r : ℕ} (H T : Fin r → ℝ) : ℝ :=
  @ite ℝ (∀ i : Fin r, H i ≤ T i) (Classical.propDecidable _) 1 0
/-- Complexified vector $(T_0, \dots, T_{r-1}) \in \mathbb{C}^r$ of $T \in \mathbb{R}^r$. -/
def chamberEvalVec {r : ℕ} (T : Fin r → ℝ) : Fin r → ℂ :=
  fun i => (T i : ℂ)
/-- Family of chamber-truncated complex linear functionals paired with a regularity threshold and
candidate multivariate polynomial expansion in $T \in \mathbb{R}^r$. -/
structure TruncatedTraceFamily (r : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Coordinatewise regularity threshold $B \in \mathbb{R}^r$ above which polynomiality holds. -/
  threshold : Fin r → ℝ
  /-- Candidate $\mathbb{C}$-linear map $f \mapsto P_f \in \mathbb{C}[T_0, \dots, T_{r-1}]$. -/
  polyMap : V →ₗ[ℂ] MvPolynomial (Fin r) ℂ
  /-- Truncated integral functional $(T, f) \mapsto J^T(f) \in \mathbb{C}$. -/
  truncEval : (Fin r → ℝ) → V → ℂ
/-- Asymptotic agreement of the truncated trace $J^T(f)$ with $P_f(T)$ above threshold. -/
def IsAsymptoticallyPolynomial {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : TruncatedTraceFamily r V) : Prop :=
  ∀ T : Fin r → ℝ, (∀ i : Fin r, F.threshold i < T i) →
    ∀ f : V, F.truncEval T f = MvPolynomial.eval (chamberEvalVec T) (F.polyMap f)
/-- Regularized Arthur–Zydor trace distribution $I(f) = P_f(0)$ extracted at $T = 0$. -/
noncomputable def regularizedTrace {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : TruncatedTraceFamily r V) : V →ₗ[ℂ] ℂ where
  toFun f := MvPolynomial.constantCoeff (F.polyMap f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by
    rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
      RingHom.id_apply, smul_eq_mul]
/-- The positive Weyl chamber is closed under coordinatewise vector addition. -/
theorem isPositiveChamber_add {r : ℕ} {T₁ T₂ : Fin r → ℝ}
    (h₁ : IsPositiveChamber T₁) (h₂ : IsPositiveChamber T₂) : IsPositiveChamber (T₁ + T₂) :=
  fun i => add_pos (h₁ i) (h₂ i)
/-- Positive-chamber translation produces an obtuse-cone dominant shift over every subset $J$. -/
theorem isDominantShift_add_of_pos {r : ℕ} (J : Finset (Fin r)) (T : Fin r → ℝ)
    {D : Fin r → ℝ} (hD : IsPositiveChamber D) : IsDominantShift J (T + D) T :=
  fun i _hi => lt_add_of_pos_right (T i) (hD i)
/-- On the maximal Levi subset $J = \mathrm{univ}$, the obtuse-cone indicator equals $1$. -/
@[scoped simp]
theorem obtuseConeChar_univ {r : ℕ} (H T : Fin r → ℝ) : obtuseConeChar Finset.univ H T = 1 := by
  classical
  unfold obtuseConeChar
  split_ifs with hdom
  · rfl
  · exact False.elim (hdom (fun i hi => False.elim (hi (Finset.mem_univ i))))
/-- On the maximal Levi subset $J = \mathrm{univ}$, the parabolic sign equals $1$. -/
@[scoped simp]
theorem parabolicSign_univ {r : ℕ} : parabolicSign (Finset.univ : Finset (Fin r)) = 1 := by
  unfold parabolicSign
  rw [Finset.compl_univ, Finset.card_empty, pow_zero]
/-- Simultaneous translation of $H$ and $T$ leaves every obtuse-cone indicator unchanged. -/
theorem obtuseConeChar_add_right {r : ℕ} (J : Finset (Fin r)) (H T C : Fin r → ℝ) :
    obtuseConeChar J (H + C) (T + C) = obtuseConeChar J H T := by
  classical
  unfold obtuseConeChar
  have hiff : IsDominantShift J (H + C) (T + C) ↔ IsDominantShift J H T := by
    unfold IsDominantShift
    simp only [Pi.add_apply, add_lt_add_iff_right]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ (hiff.mp h₁))
  · exact False.elim (h₁ (hiff.mpr h₂))
  · rfl
/-- Every parabolic obtuse-cone indicator is idempotent in $\mathbb{R}$. -/
theorem obtuseConeChar_mul_self {r : ℕ} (J : Finset (Fin r)) (H T : Fin r → ℝ) :
    obtuseConeChar J H T * obtuseConeChar J H T = obtuseConeChar J H T := by
  classical
  unfold obtuseConeChar
  split_ifs with h
  · ring
  · ring
/-- At the boundary $H = T$, the compact Siegel chamber indicator evaluates to $1$. -/
@[scoped simp]
theorem compactSiegelChar_self {r : ℕ} (T : Fin r → ℝ) : compactSiegelChar T T = 1 := by
  classical
  unfold compactSiegelChar
  split_ifs with h
  · rfl
  · exact False.elim (h (fun _i => le_rfl))
/-- Strict dominance on any coordinate forces the compact Siegel chamber indicator to vanish. -/
theorem compactSiegelChar_eq_zero_of_lt {r : ℕ} {H T : Fin r → ℝ} (i₀ : Fin r)
    (hi₀ : T i₀ < H i₀) : compactSiegelChar H T = 0 := by
  classical
  unfold compactSiegelChar
  split_ifs with h
  · exact False.elim (not_le_of_gt hi₀ (h i₀))
  · rfl
private theorem alternating_powerset_sum {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ K ∈ S.powerset, (-1 : ℝ) ^ K.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [↓reduceIte, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        pow_zero]
  | @insert a T ha _ih =>
      have hne : insert a T ≠ ∅ := Finset.insert_ne_empty a T
      simp only [hne, ↓reduceIte]
      rw [Finset.powerset_insert, Finset.sum_union]
      · have hins : (∑ K ∈ T.powerset.image (insert a), (-1 : ℝ) ^ K.card) =
            -(∑ K ∈ T.powerset, (-1 : ℝ) ^ K.card) := by
          rw [Finset.sum_image, ← Finset.sum_neg_distrib]
          · refine Finset.sum_congr rfl fun K hK => ?_
            have haK : a ∉ K := fun hmem => ha (Finset.mem_powerset.mp hK hmem)
            rw [Finset.card_insert_of_notMem haK, pow_succ]
            ring
          · intro K₁ hK₁ K₂ hK₂ heq
            have ha₁ : a ∉ K₁ := fun hmem => ha (Finset.mem_powerset.mp hK₁ hmem)
            have ha₂ : a ∉ K₂ := fun hmem => ha (Finset.mem_powerset.mp hK₂ hmem)
            simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
              congrArg (fun X => Finset.erase X a) heq
        rw [hins, add_neg_cancel]
      · rw [Finset.disjoint_left]
        intro K hKT hKimg
        rcases Finset.mem_image.mp hKimg with ⟨L, _hL, rfl⟩
        exact ha (Finset.mem_powerset.mp hKT (Finset.mem_insert_self a L))
/-- Langlands–Arthur alternating parabolic truncation identity on the Boolean Levi lattice:
$\sum_{J} (-1)^{|J^c|} \widehat{\tau}_J(H - T) = F^G(H, T)$ for all $H, T \in \mathbb{R}^r$. -/
theorem langlands_arthur_alternating_sum {r : ℕ} (H T : Fin r → ℝ) :
    (∑ J : Finset (Fin r), parabolicSign J * obtuseConeChar J H T) = compactSiegelChar H T := by
  classical
  let A : Finset (Fin r) := Finset.univ.filter (fun i => H i ≤ T i)
  have hdom_iff : ∀ J : Finset (Fin r), IsDominantShift J H T ↔ A ⊆ J := by
    intro J
    refine ⟨fun hJ i hiA => ?_, fun hsub i hiJ => ?_⟩
    · by_contra hiJ
      exact not_lt_of_ge (Finset.mem_filter.mp hiA).2 (hJ i hiJ)
    · by_contra hnotlt
      exact hiJ (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_not_gt hnotlt⟩))
  have hrewrite : (∑ J : Finset (Fin r), parabolicSign J * obtuseConeChar J H T) =
      ∑ J : Finset (Fin r), if A ⊆ J then (-1 : ℝ) ^ (Jᶜ : Finset (Fin r)).card else 0 := by
    refine Finset.sum_congr rfl fun J _hJ => ?_
    unfold parabolicSign obtuseConeChar
    split_ifs with h₁ h₂ h₂
    · exact mul_one _
    · exact False.elim (h₂ ((hdom_iff J).mp h₁))
    · exact False.elim (h₁ ((hdom_iff J).mpr h₂))
    · exact mul_zero _
  rw [hrewrite, ← Finset.sum_filter]
  have hbij : (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin r) => A ⊆ J),
        (-1 : ℝ) ^ (Jᶜ : Finset (Fin r)).card) =
      ∑ K ∈ (Aᶜ : Finset (Fin r)).powerset, (-1 : ℝ) ^ K.card := by
    refine Finset.sum_bij (fun J _hJ => Jᶜ) ?_ ?_ ?_ (fun _J _hJ => rfl)
    · exact fun J hJ =>
        Finset.mem_powerset.mpr (Finset.compl_subset_compl.mpr (Finset.mem_filter.mp hJ).2)
    · exact fun _J₁ _hJ₁ _J₂ _hJ₂ heq => compl_inj_iff.mp heq
    · intro K hK
      refine ⟨Kᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, compl_compl K⟩
      simpa only [compl_compl] using Finset.compl_subset_compl.mpr (Finset.mem_powerset.mp hK)
  rw [hbij, alternating_powerset_sum]
  unfold compactSiegelChar
  have hA_compl_empty : (Aᶜ : Finset (Fin r)) = ∅ ↔ ∀ i : Fin r, H i ≤ T i := by
    rw [Finset.compl_eq_empty_iff, Finset.eq_univ_iff_forall]
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ (hA_compl_empty.mp h₁))
  · exact False.elim (h₁ (hA_compl_empty.mpr h₂))
  · rfl
/-- Evaluating the chamber vector at the origin yields $0 \in \mathbb{C}^r$. -/
@[scoped simp]
theorem chamberEvalVec_zero {r : ℕ} : chamberEvalVec (0 : Fin r → ℝ) = 0 := by
  ext i
  simp only [chamberEvalVec, Pi.zero_apply, Complex.ofReal_zero]
/-- Chamber vector embedding into $\mathbb{C}^r$ is additive. -/
theorem chamberEvalVec_add {r : ℕ} (T₁ T₂ : Fin r → ℝ) :
    chamberEvalVec (T₁ + T₂) = chamberEvalVec T₁ + chamberEvalVec T₂ := by
  ext i
  simp only [chamberEvalVec, Pi.add_apply, Complex.ofReal_add]
/-- Two multivariate polynomials in $\mathbb{C}[X_0, \dots, X_{r-1}]$ agreeing on a translated
open real chamber $\{T \in \mathbb{R}^r \mid \forall i,\, B_i < T_i\}$ are identically equal. -/
theorem mvPolynomial_eq_of_deep_chamber_eq {r : ℕ} (B : Fin r → ℝ) {P Q : MvPolynomial (Fin r) ℂ}
    (heq : ∀ T : Fin r → ℝ, (∀ i : Fin r, B i < T i) →
      MvPolynomial.eval (chamberEvalVec T) P = MvPolynomial.eval (chamberEvalVec T) Q) :
    P = Q := by
  let stepPt : Fin r → ℕ → ℝ := fun i k => B i + ((k : ℝ) + 1)
  let s : Fin r → Set ℂ := fun i => Set.range (fun k : ℕ => (stepPt i k : ℂ))
  have hs_inf : ∀ i : Fin r, (s i).Infinite := fun i =>
    Set.infinite_range_of_injective fun a b hab => by
      have hreal : stepPt i a = stepPt i b := Complex.ofReal_injective hab
      dsimp only [stepPt] at hreal
      exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  refine MvPolynomial.funext_set s hs_inf fun x hx => ?_
  choose k hk using fun i : Fin r => hx i (Set.mem_univ i)
  let T : Fin r → ℝ := fun i => stepPt i (k i)
  have hTB : ∀ i : Fin r, B i < T i := fun i => by
    dsimp only [T, stepPt]
    have hkpos : (0 : ℝ) < (k i : ℝ) + 1 := by positivity
    linarith
  rw [← (funext hk : chamberEvalVec T = x)]
  exact heq T hTB
/-- Agreement of multivariate polynomials on a translated open real chamber uniquely determines
their constant terms at $T = 0$. -/
theorem constantCoeff_eq_of_deep_chamber_eq {r : ℕ} (B : Fin r → ℝ) {P Q : MvPolynomial (Fin r) ℂ}
    (heq : ∀ T : Fin r → ℝ, (∀ i : Fin r, B i < T i) →
      MvPolynomial.eval (chamberEvalVec T) P = MvPolynomial.eval (chamberEvalVec T) Q) :
    MvPolynomial.constantCoeff P = MvPolynomial.constantCoeff Q := by
  rw [mvPolynomial_eq_of_deep_chamber_eq B heq]
/-- Evaluation formula for the regularized trace linear functional. -/
@[scoped simp]
theorem regularizedTrace_apply {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : TruncatedTraceFamily r V) (f : V) :
    regularizedTrace F f = MvPolynomial.constantCoeff (F.polyMap f) :=
  rfl
/-- Uniqueness of the Arthur–Zydor regularized trace $I(f) = P_f(0)$: any two asymptotically
polynomial truncated trace families agreeing deep in the chamber share identical polynomial maps
and identical regularized traces. -/
theorem regularizedTrace_unique {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F₁ F₂ : TruncatedTraceFamily r V}
    (h₁ : IsAsymptoticallyPolynomial F₁) (h₂ : IsAsymptoticallyPolynomial F₂)
    (heq : ∀ T : Fin r → ℝ, (∀ i : Fin r, max (F₁.threshold i) (F₂.threshold i) < T i) →
      ∀ f : V, F₁.truncEval T f = F₂.truncEval T f) :
    F₁.polyMap = F₂.polyMap ∧ regularizedTrace F₁ = regularizedTrace F₂ := by
  have hpoly : F₁.polyMap = F₂.polyMap := by
    refine LinearMap.ext fun f => mvPolynomial_eq_of_deep_chamber_eq
      (fun i => max (F₁.threshold i) (F₂.threshold i)) fun T hT => ?_
    rw [← h₁ T (fun i => lt_of_le_of_lt (le_max_left _ _) (hT i)) f,
      ← h₂ T (fun i => lt_of_le_of_lt (le_max_right _ _) (hT i)) f]
    exact heq T hT f
  refine ⟨hpoly, LinearMap.ext fun f => ?_⟩
  simp only [regularizedTrace_apply, hpoly]
/-- When $P_f$ is constant, the regularized trace equals $J^T(f)$ at every regular parameter $T$. -/
theorem regularizedTrace_eq_truncEval_of_const {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {F : TruncatedTraceFamily r V}
    (hF : IsAsymptoticallyPolynomial F) {f : V} {c : ℂ}
    (hconst : F.polyMap f = MvPolynomial.C c) {T : Fin r → ℝ}
    (hT : ∀ i : Fin r, F.threshold i < T i) : regularizedTrace F f = F.truncEval T f := by
  rw [regularizedTrace_apply, hF T hT f, hconst, MvPolynomial.constantCoeff_C,
    MvPolynomial.eval_C]

/-! ### 2. Unramified Satake Parameters, Isobaric Induction, and Hecke Separation -/

/-- Reciprocal unramified Satake characteristic polynomial
$P_{\mathcal{S}}(X) = \prod_{i=0}^{m-1} (1 - \alpha_i X) \in \mathbb{C}[X]$. -/
noncomputable def satakeCharPoly {m : ℕ} (α : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i : Fin m, (1 - Polynomial.C (α i) * Polynomial.X)
/-- Monic spectral Satake polynomial $Q_{\mathcal{S}}(X) = \prod_{i=0}^{m-1} (X - \alpha_i)$. -/
noncomputable def satakeMonicPoly {m : ℕ} (α : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))
/-- Degree-$k$ unramified Hecke power-sum eigenvalue $\lambda_k(\alpha) = \sum_i \alpha_i^k$. -/
def satakePowerTrace {m : ℕ} (α : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin m, α i ^ k
/-- Weyl-group $S_m$-orbit equivalence of unramified Satake parameter tuples. -/
def SameSatakeClass {m : ℕ} (α β : Fin m → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), α ∘ σ = β
/-- Isobaric parabolic induction $\alpha_1 \boxplus \alpha_2$ of unramified Satake parameters. -/
def isobaricSatake {m₁ m₂ : ℕ} (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) : Fin (m₁ + m₂) → ℂ :=
  Fin.append α₁ α₂
/-- Lagrange Hecke multiplier polynomial isolating node $i_0$ within a finite index set $s$. -/
noncomputable def heckeProjectorPoly {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℂ) (i₀ : ι) : Polynomial ℂ :=
  Lagrange.basis s v i₀
/-- Finite coarse spectral decomposition of a linear trace functional into $k$ rank-$m$
coarse Satake classes equipped with an unramified polynomial Hecke multiplier action. -/
structure CoarseSpectralExpansion (m k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Unramified rank-$m$ Satake parameter attached to each coarse class $i \in \mathrm{Fin}\,k$. -/
  satakeParam : Fin k → Fin m → ℂ
  /-- Unramified polynomial Hecke multiplier action $M \mapsto (f \mapsto M \star f)$ on $V$. -/
  heckeAct : Polynomial ℂ → V →ₗ[ℂ] V
  /-- Coarse class trace linear functional $I_{\chi_i} : V \to \mathbb{C}$ for each class $i$. -/
  classTrace : Fin k → V →ₗ[ℂ] ℂ
/-- Eigenvalue compatibility of a coarse spectral expansion under polynomial Hecke multipliers. -/
def IsHeckeEigenExpansion {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : CoarseSpectralExpansion m k V) : Prop :=
  ∀ (i : Fin k) (M : Polynomial ℂ) (f : V),
    E.classTrace i (E.heckeAct M f) =
      M.eval (satakePowerTrace (E.satakeParam i) 1) * E.classTrace i f
/-- Total coarse spectral trace $I(f) = \sum_{i=0}^{k-1} I_{\chi_i}(f)$ summed over all classes. -/
def totalCoarseTrace {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : CoarseSpectralExpansion m k V) : V →ₗ[ℂ] ℂ :=
  ∑ i : Fin k, E.classTrace i
/-- Every reciprocal Satake characteristic polynomial evaluates to $1$ at $X = 0$. -/
@[scoped simp]
theorem satakeCharPoly_eval_zero {m : ℕ} (α : Fin m → ℂ) : (satakeCharPoly α).eval 0 = 1 := by
  unfold satakeCharPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _hi => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_zero, sub_zero]
/-- Zeroth Hecke power-sum trace equals the rank $m$. -/
@[scoped simp]
theorem satakePowerTrace_zero {m : ℕ} (α : Fin m → ℂ) : satakePowerTrace α 0 = (m : ℂ) := by
  unfold satakePowerTrace
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
/-- Reciprocal inversion identity $z^m P_{\mathcal{S}}(u) = Q_{\mathcal{S}}(z)$ for $z u = 1$. -/
theorem satakeCharPoly_reciprocal {m : ℕ} (α : Fin m → ℂ) {z u : ℂ} (hzu : z * u = 1) :
    z ^ m * (satakeCharPoly α).eval u = (satakeMonicPoly α).eval z := by
  unfold satakeCharPoly satakeMonicPoly
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hzm : z ^ m = ∏ _i : Fin m, z := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hzm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _hi => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  calc
    z * (1 - α i * u) = z - α i * (z * u) := by ring
    _ = z - α i * 1 := by rw [hzu]
    _ = z - α i := by ring
/-- Reflexivity of Weyl-orbit Satake equivalence. -/
theorem sameSatakeClass_refl {m : ℕ} (α : Fin m → ℂ) : SameSatakeClass α α :=
  ⟨Equiv.refl (Fin m), rfl⟩
/-- Symmetry of Weyl-orbit Satake equivalence. -/
theorem sameSatakeClass_symm {m : ℕ} {α β : Fin m → ℂ} (h : SameSatakeClass α β) :
    SameSatakeClass β α := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨σ.symm, funext fun i => ?_⟩
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
/-- Transitivity of Weyl-orbit Satake equivalence. -/
theorem sameSatakeClass_trans {m : ℕ} {α β γ : Fin m → ℂ}
    (h₁ : SameSatakeClass α β) (h₂ : SameSatakeClass β γ) : SameSatakeClass α γ := by
  rcases h₁ with ⟨σ₁, rfl⟩
  rcases h₂ with ⟨σ₂, rfl⟩
  exact ⟨σ₂.trans σ₁, rfl⟩
/-- Weyl-equivalent Satake tuples have identical characteristic polynomials and power traces. -/
theorem satake_invariants_of_sameSatakeClass {m : ℕ} {α β : Fin m → ℂ}
    (h : SameSatakeClass α β) (k : ℕ) :
    satakeCharPoly α = satakeCharPoly β ∧ satakePowerTrace α k = satakePowerTrace β k := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨(Equiv.prod_comp σ (fun i => 1 - Polynomial.C (α i) * Polynomial.X)).symm,
    (Equiv.sum_comp σ (fun i => α i ^ k)).symm⟩
private theorem satakeMonicPoly_roots {m : ℕ} (α : Fin m → ℂ) :
    (satakeMonicPoly α).roots = Finset.univ.val.map α := by
  classical
  unfold satakeMonicPoly
  have hne : (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _hi => Polynomial.X_sub_C_ne_zero (α i)
  rw [Polynomial.roots_prod _ Finset.univ hne]
  have hbind : (Finset.univ.val.bind (fun i : Fin m => (Polynomial.X - Polynomial.C (α i)).roots)) =
      (Finset.univ.val.bind (fun i : Fin m => ({α i} : Multiset ℂ))) :=
    Multiset.bind_congr fun i _hi => Polynomial.roots_X_sub_C (α i)
  rw [hbind]
  simp only [Multiset.bind_singleton]
private theorem fiber_card_eq_multiset_count {m : ℕ} (α : Fin m → ℂ) (z : ℂ)
    [DecidablePred fun i : Fin m => α i = z] :
    Fintype.card {i : Fin m // α i = z} = Multiset.count z (Finset.univ.val.map α) := by
  rw [Fintype.card_subtype, Multiset.count_map]
  change (Multiset.filter (fun i : Fin m => α i = z) Finset.univ.val).card =
    (Multiset.filter (fun i : Fin m => z = α i) Finset.univ.val).card
  exact congrArg Multiset.card (Multiset.filter_congr fun _i _hi => eq_comm)
/-- Exact Weyl-orbit classification: two unramified Satake tuples lie in the same $S_m$-orbit
if and only if their monic spectral Satake polynomials coincide. -/
theorem sameSatakeClass_iff_satakeMonicPoly_eq {m : ℕ} (α β : Fin m → ℂ) :
    SameSatakeClass α β ↔ satakeMonicPoly α = satakeMonicPoly β := by
  classical
  refine ⟨?_, fun hpoly => ?_⟩
  · rintro ⟨σ, rfl⟩
    exact (Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (α i))).symm
  · have hroots : Finset.univ.val.map α = Finset.univ.val.map β := by
      rw [← satakeMonicPoly_roots α, ← satakeMonicPoly_roots β, hpoly]
    have hfiber : ∀ z : ℂ, {j : Fin m // β j = z} ≃ {i : Fin m // α i = z} := fun z =>
      Fintype.equivOfCardEq (by
        rw [fiber_card_eq_multiset_count β z, fiber_card_eq_multiset_count α z, hroots])
    exact ⟨Equiv.ofFiberEquiv hfiber, funext (Equiv.ofFiberEquiv_map hfiber)⟩
/-- Isobaric parabolic induction multiplies reciprocal Satake characteristic polynomials and
adds unramified Hecke power-sum eigenvalues across all degrees without supercuspidal assumptions. -/
theorem isobaricSatake_multiplicative {m₁ m₂ : ℕ} (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) (k : ℕ) :
    satakeCharPoly (isobaricSatake α₁ α₂) = satakeCharPoly α₁ * satakeCharPoly α₂ ∧
      satakePowerTrace (isobaricSatake α₁ α₂) k =
        satakePowerTrace α₁ k + satakePowerTrace α₂ k := by
  constructor
  · unfold satakeCharPoly isobaricSatake
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  · unfold satakePowerTrace isobaricSatake
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
/-- Diagonal and off-diagonal evaluation of the Lagrange Hecke projector polynomial. -/
theorem heckeProjectorPoly_eval {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℂ}
    (hv : Set.InjOn v s) {i₀ j : ι} (hi₀ : i₀ ∈ s) (hj : j ∈ s) :
    (heckeProjectorPoly s v i₀).eval (v i₀) = 1 ∧
      (j ≠ i₀ → (heckeProjectorPoly s v i₀).eval (v j) = 0) :=
  ⟨Lagrange.eval_basis_self hv hi₀, fun hjne => Lagrange.eval_basis_of_ne hjne.symm hj⟩
/-- Pointwise evaluation formula for the total coarse spectral trace. -/
@[scoped simp]
theorem totalCoarseTrace_apply {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : CoarseSpectralExpansion m k V) (f : V) :
    totalCoarseTrace E f = ∑ i : Fin k, E.classTrace i f :=
  LinearMap.sum_apply Finset.univ E.classTrace f
/-- Unramified Hecke multiplier separation of coarse spectral classes: if first Hecke traces
distinguish the $k$ coarse classes, the Lagrange Hecke projector isolates every single class
$I_{\chi_{i_0}}(f)$ out of the total coarse trace without any supercuspidal support assumption. -/
theorem coarse_class_isolation_by_hecke {m k : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {E : CoarseSpectralExpansion m k V}
    (heigen : IsHeckeEigenExpansion E)
    (hinj : Function.Injective (fun i : Fin k => satakePowerTrace (E.satakeParam i) 1))
    (i₀ : Fin k) (f : V) :
    totalCoarseTrace E
        (E.heckeAct
          (heckeProjectorPoly Finset.univ
            (fun i : Fin k => satakePowerTrace (E.satakeParam i) 1) i₀) f) =
      E.classTrace i₀ f := by
  let v : Fin k → ℂ := fun i => satakePowerTrace (E.satakeParam i) 1
  have hv : Set.InjOn v (Finset.univ : Finset (Fin k)) := hinj.injOn
  rw [totalCoarseTrace_apply]
  have hterm : (∑ i : Fin k, E.classTrace i (E.heckeAct (heckeProjectorPoly Finset.univ v i₀) f)) =
      ∑ i : Fin k, if i = i₀ then E.classTrace i₀ f else 0 := by
    refine Finset.sum_congr rfl fun i _hi => ?_
    rw [heigen i (heckeProjectorPoly Finset.univ v i₀) f]
    change (heckeProjectorPoly Finset.univ v i₀).eval (v i) * E.classTrace i f =
      if i = i₀ then E.classTrace i₀ f else 0
    by_cases hi : i = i₀
    · subst hi
      rw [(heckeProjectorPoly_eval hv (Finset.mem_univ i) (Finset.mem_univ i)).1, one_mul]
      simp only [↓reduceIte]
    · rw [(heckeProjectorPoly_eval hv (Finset.mem_univ i₀) (Finset.mem_univ i)).2 hi, zero_mul]
      simp only [hi, ↓reduceIte]
  rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Vandermonde power-moment uniqueness: if first Hecke eigenvalues are pairwise distinct and
the iterated Hecke power traces $I((X^r) \star f)$ vanish for $0 \le r < k$, every individual
coarse spectral component $I_{\chi_i}(f)$ vanishes. -/
theorem coarse_spectral_uniqueness_vandermonde {m k : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {E : CoarseSpectralExpansion m k V}
    (heigen : IsHeckeEigenExpansion E)
    (hinj : Function.Injective (fun i : Fin k => satakePowerTrace (E.satakeParam i) 1)) {f : V}
    (hmom : ∀ r : Fin k, totalCoarseTrace E (E.heckeAct (Polynomial.X ^ r.val) f) = 0) :
    ∀ i : Fin k, E.classTrace i f = 0 := by
  let v : Fin k → ℂ := fun i => satakePowerTrace (E.satakeParam i) 1
  have hvan : ∀ r : Fin k, (∑ i : Fin k, E.classTrace i f * v i ^ (r : ℕ)) = 0 := by
    intro r
    have hr := hmom r
    rw [totalCoarseTrace_apply] at hr
    rw [← hr]
    refine Finset.sum_congr rfl fun i _hi => ?_
    rw [heigen i (Polynomial.X ^ r.val) f, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hvan)
/-- Multi-place linear combination reduction: for any finite family $s$ separated jointly by two
commuting Hecke eigenvalue maps $(\mu_1, \mu_2)$, there exists $c \in \mathbb{C}$ such
that the single combined eigenvalue $\mu_1 + c \mu_2$ is injective on $s$. -/
theorem multiplace_linear_separator_exists {ι : Type*} (s : Finset ι)
    {μ₁ μ₂ : ι → ℂ} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ₁ i ≠ μ₁ j ∨ μ₂ i ≠ μ₂ j) :
    ∃ c : ℂ, Set.InjOn (fun i => μ₁ i + c * μ₂ i) s := by
  classical
  let pairs : Finset (ι × ι) := (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ μ₂ p.1 ≠ μ₂ p.2)
  let bad : Finset ℂ := pairs.image (fun p => (μ₁ p.2 - μ₁ p.1) * (μ₂ p.1 - μ₂ p.2)⁻¹)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c, fun i hi j hj heq => ?_⟩
  dsimp only at heq
  by_contra hne
  by_cases h₂ : μ₂ i = μ₂ j
  · have hlin : μ₁ i + c * μ₂ j = μ₁ j + c * μ₂ j :=
      (congrArg (μ₁ i + c * ·) h₂.symm).trans heq
    rcases hsep i hi j hj hne with hne₁ | hne₂
    · exact hne₁ (add_right_cancel hlin)
    · exact hne₂ h₂
  · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hne, h₂⟩
    have hdiff_ne : μ₂ i - μ₂ j ≠ 0 := sub_ne_zero.mpr h₂
    have hmul : c * (μ₂ i - μ₂ j) = μ₁ j - μ₁ i := by
      calc
        c * (μ₂ i - μ₂ j) = (μ₁ i + c * μ₂ i) - (μ₁ i + c * μ₂ j) := by ring
        _ = (μ₁ j + c * μ₂ j) - (μ₁ i + c * μ₂ j) := by rw [heq]
        _ = μ₁ j - μ₁ i := by ring
    have hc_val : c = (μ₁ j - μ₁ i) * (μ₂ i - μ₂ j)⁻¹ := by
      calc
        c = c * (μ₂ i - μ₂ j) * (μ₂ i - μ₂ j)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hdiff_ne, mul_one]
        _ = (μ₁ j - μ₁ i) * (μ₂ i - μ₂ j)⁻¹ := by rw [hmul]
    apply hc
    rw [hc_val]
    exact Finset.mem_image_of_mem _ hp

/-! ### 3. Jacquet–Rallis Block Invariants, Symmetries, and Orbital Reconstruction -/

/-- Top-left $n \times n$ block $A(X) \in M_n(\mathbb{C})$ of $X \in M_{n+1}(\mathbb{C})$. -/
def jrTopBlock {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => X i.castSucc j.castSucc
/-- Top-right $n$-component column vector $u(X) \in \mathbb{C}^n$ of $X \in M_{n+1}(\mathbb{C})$. -/
def jrColVec {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Fin n → ℂ :=
  fun i => X i.castSucc (Fin.last n)
/-- Bottom-left $n$-component row vector $v(X) \in \mathbb{C}^n$ of $X \in M_{n+1}(\mathbb{C})$. -/
def jrRowVec {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Fin n → ℂ :=
  fun j => X (Fin.last n) j.castSucc
/-- Bottom-right corner scalar $d(X) = X_{n, n} \in \mathbb{C}$ of $X \in M_{n+1}(\mathbb{C})$. -/
def jrCornerScalar {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ :=
  X (Fin.last n) (Fin.last n)
/-- Block-diagonal embedding $\iota(h) = \mathrm{diag}(h, 1)$ into $M_{n+1}(\mathbb{C})$. -/
def glBlockEmbed {n : ℕ} (h : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Fin.lastCases (Fin.lastCases 1 (fun _j => 0)) (fun i => Fin.lastCases 0 (fun j => h i j))
/-- Jacquet–Rallis $\mathrm{GL}_n(\mathbb{C})$-conjugation action
$(h, X) \mapsto \iota(h) X \iota(h^{-1})$ on $M_{n+1}(\mathbb{C})$. -/
def jrConjAct {n : ℕ} (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  glBlockEmbed h.val * X * glBlockEmbed h.inv
/-- Characteristic polynomial $\det(T I_n - A(X))$ of the top-left $n \times n$ block. -/
noncomputable def jrBlockCharPoly {n : ℕ}
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Polynomial ℂ :=
  (jrTopBlock X).charpoly
/-- Degree-$k$ Jacquet–Rallis cyclic Krylov pairing $b_k(X) = v(X)^T A(X)^k u(X) \in \mathbb{C}$. -/
def jrCyclicPair {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℕ) : ℂ :=
  dotProduct (jrRowVec X) (((jrTopBlock X) ^ k).mulVec (jrColVec X))
/-- Equality of the complete family of Jacquet–Rallis polynomial invariants between two matrices
$X, Y \in M_{n+1}(\mathbb{C})$: characteristic polynomials and cyclic pairings. -/
def HaveMatchingJRInvariants {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  X.charpoly = Y.charpoly ∧ jrBlockCharPoly X = jrBlockCharPoly Y ∧
    ∀ k : Fin n, jrCyclicPair X k.val = jrCyclicPair Y k.val
/-- $n \times n$ Krylov controllability matrix whose $j$-th column is $A(X)^j u(X)$. -/
def jrKrylovMatrix {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (((jrTopBlock X) ^ j.val).mulVec (jrColVec X)) i
/-- Regular Jacquet–Rallis cyclicity: invertibility of the column and row Krylov matrices. -/
def IsJRCyclic {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  IsUnit (jrKrylovMatrix X).det ∧ IsUnit (jrKrylovMatrix X.transpose).det
private theorem glBlockEmbed_cast_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    glBlockEmbed M i.castSucc j.castSucc = M i j := by
  simp only [glBlockEmbed, Fin.lastCases_castSucc]
private theorem glBlockEmbed_cast_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    glBlockEmbed M i.castSucc (Fin.last n) = 0 := by
  simp only [glBlockEmbed, Fin.lastCases_castSucc, Fin.lastCases_last]
private theorem glBlockEmbed_last_cast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    glBlockEmbed M (Fin.last n) j.castSucc = 0 := by
  simp only [glBlockEmbed, Fin.lastCases_last, Fin.lastCases_castSucc]
private theorem glBlockEmbed_last_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    glBlockEmbed M (Fin.last n) (Fin.last n) = 1 := by
  simp only [glBlockEmbed, Fin.lastCases_last]
/-- The $(n, 1)$ block embedding preserves the identity matrix. -/
@[scoped simp]
theorem glBlockEmbed_one {n : ℕ} : glBlockEmbed (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext p q
  refine Fin.lastCases ?_ (fun i => ?_) p
  · refine Fin.lastCases ?_ (fun j => ?_) q
    · rw [glBlockEmbed_last_last, Matrix.one_apply_eq]
    · rw [glBlockEmbed_last_cast, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
  · refine Fin.lastCases ?_ (fun j => ?_) q
    · rw [glBlockEmbed_cast_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
    · rw [glBlockEmbed_cast_cast]
      simp only [Matrix.one_apply, Fin.castSucc_inj]
/-- The $(n, 1)$ block embedding is multiplicative on $M_n(\mathbb{C})$. -/
theorem glBlockEmbed_mul {n : ℕ} (h₁ h₂ : Matrix (Fin n) (Fin n) ℂ) :
    glBlockEmbed (h₁ * h₂) = glBlockEmbed h₁ * glBlockEmbed h₂ := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) p
  · refine Fin.lastCases ?_ (fun j => ?_) q
    · simp only [glBlockEmbed_last_cast, glBlockEmbed_last_last, zero_mul,
        Finset.sum_const_zero, mul_one, zero_add]
    · simp only [glBlockEmbed_last_cast, glBlockEmbed_last_last, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_add]
  · refine Fin.lastCases ?_ (fun j => ?_) q
    · simp only [glBlockEmbed_cast_cast, glBlockEmbed_cast_last, glBlockEmbed_last_last,
        mul_zero, Finset.sum_const_zero, zero_mul, zero_add]
    · simp only [glBlockEmbed_cast_cast, glBlockEmbed_cast_last, glBlockEmbed_last_cast,
        zero_mul, add_zero, Matrix.mul_apply]
/-- The $(n, 1)$ block embedding commutes with conjugate transposition. -/
theorem glBlockEmbed_conjTranspose {n : ℕ} (h : Matrix (Fin n) (Fin n) ℂ) :
    (glBlockEmbed h).conjTranspose = glBlockEmbed h.conjTranspose := by
  ext p q
  rw [Matrix.conjTranspose_apply]
  refine Fin.lastCases ?_ (fun i => ?_) p
  · refine Fin.lastCases ?_ (fun j => ?_) q
    · rw [glBlockEmbed_last_last, glBlockEmbed_last_last, star_one]
    · rw [glBlockEmbed_cast_last, glBlockEmbed_last_cast, star_zero]
  · refine Fin.lastCases ?_ (fun j => ?_) q
    · rw [glBlockEmbed_last_cast, glBlockEmbed_cast_last, star_zero]
    · rw [glBlockEmbed_cast_cast, glBlockEmbed_cast_cast, Matrix.conjTranspose_apply]
/-- Embedding $\mathrm{U}_n(\mathbb{C})$ via $\mathrm{diag}(U, 1)$ preserves unitarity. -/
theorem glBlockEmbed_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    glBlockEmbed U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, glBlockEmbed_conjTranspose, ← glBlockEmbed_mul,
    ← Matrix.star_eq_conjTranspose, hU, glBlockEmbed_one]
/-- Identity law for the $\mathrm{GL}_n(\mathbb{C})$-conjugation action on $M_{n+1}(\mathbb{C})$. -/
@[scoped simp]
theorem jrConjAct_one {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    jrConjAct 1 X = X := by
  unfold jrConjAct
  change glBlockEmbed 1 * X * glBlockEmbed 1 = X
  simp only [glBlockEmbed_one, one_mul, mul_one]
/-- Group-action law for $\mathrm{GL}_n(\mathbb{C})$-conjugation on $M_{n+1}(\mathbb{C})$. -/
theorem jrConjAct_mul {n : ℕ} (g h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    jrConjAct (g * h) X = jrConjAct g (jrConjAct h X) := by
  unfold jrConjAct
  have hval : (g * h).val = g.val * h.val := rfl
  have hinv : (g * h).inv = h.inv * g.inv := rfl
  rw [hval, hinv, glBlockEmbed_mul, glBlockEmbed_mul]
  simp only [Matrix.mul_assoc]
/-- Block-component transformation formulas under $\mathrm{GL}_n(\mathbb{C})$-conjugation. -/
theorem jrConjAct_blocks {n : ℕ} (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    jrTopBlock (jrConjAct h X) = h.val * jrTopBlock X * h.inv ∧
      jrColVec (jrConjAct h X) = h.val.mulVec (jrColVec X) ∧
      jrRowVec (jrConjAct h X) = Matrix.vecMul (jrRowVec X) h.inv ∧
      jrCornerScalar (jrConjAct h X) = jrCornerScalar X := by
  let A : Matrix (Fin n) (Fin n) ℂ := h.val
  let B : Matrix (Fin n) (Fin n) ℂ := h.inv
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    change (glBlockEmbed A * X * glBlockEmbed B) i.castSucc j.castSucc = (A * jrTopBlock X * B) i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, glBlockEmbed_last_cast, mul_zero, add_zero,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _hk => ?_
    rw [glBlockEmbed_cast_cast, Matrix.mul_apply, Fin.sum_univ_castSucc, glBlockEmbed_cast_last,
      zero_mul, add_zero, Matrix.mul_apply]
    exact congrArg (· * B k j) (Finset.sum_congr rfl fun l _hl => by
      rw [glBlockEmbed_cast_cast, jrTopBlock])
  · ext i
    change (glBlockEmbed A * X * glBlockEmbed B) i.castSucc (Fin.last n) = A.mulVec (jrColVec X) i
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [glBlockEmbed_cast_last, glBlockEmbed_last_last, mul_zero,
      Finset.sum_const_zero, mul_one, zero_add]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, glBlockEmbed_cast_last, zero_mul, add_zero,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _hk => by rw [glBlockEmbed_cast_cast, jrColVec]
  · ext j
    change (glBlockEmbed A * X * glBlockEmbed B) (Fin.last n) j.castSucc =
      Matrix.vecMul (jrRowVec X) B j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, glBlockEmbed_last_cast, mul_zero, add_zero,
      Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun k _hk => ?_
    rw [glBlockEmbed_cast_cast, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [glBlockEmbed_last_cast, glBlockEmbed_last_last, zero_mul,
      Finset.sum_const_zero, one_mul, zero_add, jrRowVec]
  · change (glBlockEmbed A * X * glBlockEmbed B) (Fin.last n) (Fin.last n) = jrCornerScalar X
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [glBlockEmbed_cast_last, glBlockEmbed_last_last, mul_zero,
      Finset.sum_const_zero, mul_one, zero_add]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [glBlockEmbed_last_cast, glBlockEmbed_last_last, zero_mul,
      Finset.sum_const_zero, one_mul, zero_add, jrCornerScalar]
private theorem conj_pow_generalLinear {n : ℕ} (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : (h.val * A * h.inv) ^ k = h.val * A ^ k * h.inv := by
  induction k with
  | zero =>
      simp only [pow_zero, mul_one, h.val_inv]
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        h.val * A ^ k * h.inv * (h.val * A * h.inv) =
            h.val * A ^ k * (h.inv * h.val) * A * h.inv := by
          simp only [Matrix.mul_assoc]
        _ = h.val * (A ^ k * A) * h.inv := by
          rw [h.inv_val, mul_one]
          simp only [Matrix.mul_assoc]
/-- Invariance of the top-block characteristic polynomial under $\mathrm{GL}_n(\mathbb{C})$. -/
@[scoped simp]
theorem jrBlockCharPoly_jrConjAct {n : ℕ} (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    jrBlockCharPoly (jrConjAct h X) = jrBlockCharPoly X := by
  unfold jrBlockCharPoly
  rw [(jrConjAct_blocks h X).1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h.inv_val, one_mul]
/-- Complete $\mathrm{GL}_n(\mathbb{C})$-conjugation invariance of the Jacquet–Rallis
characteristic polynomials and all cyclic pairings $b_k(X)$. -/
theorem haveMatchingJRInvariants_jrConjAct {n : ℕ} (h : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    HaveMatchingJRInvariants X (jrConjAct h X) ∧
      ∀ k : ℕ, jrCyclicPair (jrConjAct h X) k = jrCyclicPair X k := by
  have hblk := jrConjAct_blocks h X
  have hinv_emb : glBlockEmbed h.inv * glBlockEmbed h.val = 1 := by
    rw [← glBlockEmbed_mul, h.inv_val, glBlockEmbed_one]
  have hchar_amb : (jrConjAct h X).charpoly = X.charpoly := by
    unfold jrConjAct
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv_emb, one_mul]
  have hcyc : ∀ k : ℕ, jrCyclicPair (jrConjAct h X) k = jrCyclicPair X k := by
    intro k
    unfold jrCyclicPair
    rw [hblk.1, hblk.2.1, hblk.2.2.1, conj_pow_generalLinear, Matrix.mulVec_mulVec]
    have hmid : h.val * (jrTopBlock X) ^ k * h.inv * h.val = h.val * (jrTopBlock X) ^ k := by
      calc
        h.val * (jrTopBlock X) ^ k * h.inv * h.val =
            h.val * (jrTopBlock X) ^ k * (h.inv * h.val) := by
          simp only [Matrix.mul_assoc]
        _ = h.val * (jrTopBlock X) ^ k := by rw [h.inv_val, mul_one]
    rw [hmid, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h.inv_val,
      Matrix.vecMul_one]
  exact ⟨⟨hchar_amb.symm, (jrBlockCharPoly_jrConjAct h X).symm, fun k => (hcyc k.val).symm⟩, hcyc⟩
/-- Gelfand–Kazhdan / Jacquet–Rallis transpose symmetry: every matrix $X \in M_{n+1}(\mathbb{C})$
has the exact same Jacquet–Rallis invariants as its transpose $X^T$. -/
theorem haveMatchingJRInvariants_transpose {n : ℕ}
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : HaveMatchingJRInvariants X X.transpose := by
  have htop : jrTopBlock X.transpose = (jrTopBlock X).transpose := rfl
  have hcol : jrColVec X.transpose = jrRowVec X := rfl
  have hrow : jrRowVec X.transpose = jrColVec X := rfl
  refine ⟨(Matrix.charpoly_transpose X).symm, ?_, fun k => ?_⟩
  · unfold jrBlockCharPoly
    rw [htop, Matrix.charpoly_transpose]
  · unfold jrCyclicPair
    rw [htop, hcol, hrow, ← Matrix.transpose_pow, dotProduct_comm (jrColVec X),
      Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
/-- Hermitian conjugate-duality of Jacquet–Rallis cyclic pairings: if $X \in M_{n+1}(\mathbb{C})$
is Hermitian ($X^H = X$), then every cyclic pairing $b_k(X)$ is fixed by complex conjugation,
and unitary $\mathrm{U}_n(\mathbb{C})$-conjugation preserves the Hermitian property. -/
theorem jrCyclicPair_hermitian_real {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hX : X.IsHermitian) (k : ℕ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    star (jrCyclicPair X k) = jrCyclicPair X k ∧
      (glBlockEmbed U * X * (glBlockEmbed U).conjTranspose) ∈
        {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ | Y.IsHermitian} ∧
      glBlockEmbed U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  have htopH : (jrTopBlock X).conjTranspose = jrTopBlock X := by
    ext i j
    simpa only [jrTopBlock, Matrix.conjTranspose_apply] using
      congrFun (congrFun hX.eq i.castSucc) j.castSucc
  have hrowH : star (jrColVec X) = jrRowVec X := by
    ext j
    simpa only [Pi.star_apply, jrColVec, jrRowVec, Matrix.conjTranspose_apply] using
      congrFun (congrFun hX.eq (Fin.last n)) j.castSucc
  have hcolH : star (jrRowVec X) = jrColVec X := by
    ext i
    simpa only [Pi.star_apply, jrColVec, jrRowVec, Matrix.conjTranspose_apply] using
      congrFun (congrFun hX.eq i.castSucc) (Fin.last n)
  refine ⟨?_, ?_, glBlockEmbed_mem_unitaryGroup hU⟩
  · have hstar_dot : ∀ a b : Fin n → ℂ, star (dotProduct a b) = dotProduct (star a) (star b) := by
      intro a b
      unfold dotProduct
      rw [star_sum]
      refine Finset.sum_congr rfl fun i _hi => ?_
      simp only [Complex.star_def, map_mul, Pi.star_apply]
    unfold jrCyclicPair
    rw [hstar_dot, hcolH, Matrix.star_mulVec, hrowH, Matrix.conjTranspose_pow, htopH,
      dotProduct_comm (jrColVec X), Matrix.dotProduct_mulVec]
  · change (glBlockEmbed U * X * (glBlockEmbed U).conjTranspose).IsHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.eq]
    simp only [Matrix.mul_assoc]
/-- Matching ambient and top-block characteristic polynomials forces $d(X) = d(Y)$. -/
theorem jrCornerScalar_eq_of_matching {n : ℕ}
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hmatch : HaveMatchingJRInvariants X Y) :
    jrCornerScalar X = jrCornerScalar Y := by
  have htr_amb : X.trace = Y.trace := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff X, Matrix.trace_eq_neg_charpoly_nextCoeff Y,
      hmatch.1]
  have hpoly_top : (jrTopBlock X).charpoly = (jrTopBlock Y).charpoly := hmatch.2.1
  have htr_top : (jrTopBlock X).trace = (jrTopBlock Y).trace := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff (jrTopBlock X),
      Matrix.trace_eq_neg_charpoly_nextCoeff (jrTopBlock Y), hpoly_top]
  have hsplit : ∀ Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Z.trace = (jrTopBlock Z).trace + jrCornerScalar Z :=
    fun Z => Fin.sum_univ_castSucc (fun p => Z p p)
  rw [hsplit X, hsplit Y, htr_top] at htr_amb
  exact add_left_cancel htr_amb
private theorem diagonal_pow_mulVec {n : ℕ} (μ u : Fin n → ℂ) (k : ℕ) :
    ((Matrix.diagonal μ) ^ k).mulVec u = fun i => μ i ^ k * u i := by
  rw [Matrix.diagonal_pow]
  ext i
  rw [Matrix.mulVec_diagonal, Pi.pow_apply]
/-- Two matrices in $M_{n+1}(\mathbb{C})$ are equal when their four $(n, 1)$ blocks coincide. -/
theorem eq_of_jrBlocks_eq {n : ℕ} {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (htop : jrTopBlock X = jrTopBlock Y) (hcol : jrColVec X = jrColVec Y)
    (hrow : jrRowVec X = jrRowVec Y) (hcor : jrCornerScalar X = jrCornerScalar Y) : X = Y := by
  ext p q
  refine Fin.lastCases ?_ (fun i => ?_) p
  · exact Fin.lastCases hcor (fun j => congrFun hrow j) q
  · exact Fin.lastCases (congrFun hcol i) (fun j => congrFun (congrFun htop i) j) q
/-- Arbitrary-rank regular diagonal Jacquet–Rallis orbital reconstruction: if $X$ and $Y$ share
a regular diagonal top-left block $\mathrm{diag}(\mu)$ with pairwise distinct eigenvalues and
nonvanishing top-right column entries, then matching Jacquet–Rallis invariants is equivalent to
$\mathrm{GL}_n(\mathbb{C})$-conjugacy $Y = \iota(h) X \iota(h^{-1})$. -/
theorem jr_regular_diagonal_orbital_equiv {n : ℕ} {μ : Fin n → ℂ} (hinj : Function.Injective μ)
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hAX : jrTopBlock X = Matrix.diagonal μ) (hAY : jrTopBlock Y = Matrix.diagonal μ)
    (huX : ∀ i : Fin n, jrColVec X i ≠ 0) (huY : ∀ i : Fin n, jrColVec Y i ≠ 0) :
    HaveMatchingJRInvariants X Y ↔
      ∃ h : Matrix.GeneralLinearGroup (Fin n) ℂ, jrConjAct h X = Y := by
  refine ⟨fun hmatch => ?_, ?_⟩
  · have hcorner : jrCornerScalar X = jrCornerScalar Y := jrCornerScalar_eq_of_matching hmatch
    have hvan : ∀ r : Fin n,
        (∑ i : Fin n,
          (jrRowVec X i * jrColVec X i - jrRowVec Y i * jrColVec Y i) * μ i ^ (r : ℕ)) = 0 := by
      intro r
      have hpair := hmatch.2.2 r
      unfold jrCyclicPair at hpair
      rw [hAX, hAY, diagonal_pow_mulVec, diagonal_pow_mulVec] at hpair
      unfold dotProduct at hpair
      have hdiff := sub_eq_zero.mpr hpair
      rw [← Finset.sum_sub_distrib] at hdiff
      rw [← hdiff]
      exact Finset.sum_congr rfl fun _i _hi => by ring
    have hprod_zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hvan
    have hprod_eq : ∀ i : Fin n, jrRowVec X i * jrColVec X i = jrRowVec Y i * jrColVec Y i :=
      fun i => sub_eq_zero.mp (congrFun hprod_zero i)
    let uX : Fin n → ℂˣ := fun i => Units.mk0 (jrColVec X i) (huX i)
    let uY : Fin n → ℂˣ := fun i => Units.mk0 (jrColVec Y i) (huY i)
    let d : Fin n → ℂˣ := fun i => uY i * (uX i)⁻¹
    let dInv : Fin n → ℂ := fun i => (((d i)⁻¹ : ℂˣ) : ℂ)
    let h : Matrix.GeneralLinearGroup (Fin n) ℂ :=
      { val := Matrix.diagonal (fun i => (d i : ℂ))
        inv := Matrix.diagonal dInv
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one using 1
          exact congrArg Matrix.diagonal (funext fun i => Units.mul_inv (d i))
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one using 1
          exact congrArg Matrix.diagonal (funext fun i => Units.inv_mul (d i)) }
    refine ⟨h, ?_⟩
    have hblk := jrConjAct_blocks h X
    refine eq_of_jrBlocks_eq ?_ ?_ ?_ ?_
    · rw [hblk.1, hAX, hAY]
      change Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal μ *
        Matrix.diagonal dInv = Matrix.diagonal μ
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      have hdi : (d i : ℂ) * dInv i = 1 := Units.mul_inv (d i)
      calc
        (d i : ℂ) * μ i * dInv i = μ i * ((d i : ℂ) * dInv i) := by ring
        _ = μ i * 1 := by rw [hdi]
        _ = μ i := mul_one (μ i)
    · rw [hblk.2.1]
      ext i
      change (Matrix.diagonal (fun j => (d j : ℂ))).mulVec (jrColVec X) i = jrColVec Y i
      rw [Matrix.mulVec_diagonal]
      have hval : ((d i * uX i : ℂˣ) : ℂ) = (uY i : ℂ) :=
        congrArg Units.val (inv_mul_cancel_right (uY i) (uX i))
      rw [Units.val_mul] at hval
      exact hval
    · rw [hblk.2.2.1]
      ext j
      change Matrix.vecMul (jrRowVec X) (Matrix.diagonal dInv) j = jrRowVec Y j
      rw [Matrix.vecMul_diagonal]
      have hdinv_val : dInv j = (uX j : ℂ) * (((uY j)⁻¹ : ℂˣ) : ℂ) := by
        dsimp only [dInv, d]
        rw [mul_inv_rev, inv_inv, Units.val_mul]
      have hunitY : (uY j : ℂ) * (((uY j)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv (uY j)
      have huX_val : (uX j : ℂ) = jrColVec X j := rfl
      have huY_val : (uY j : ℂ) = jrColVec Y j := rfl
      rw [hdinv_val, huX_val]
      calc
        jrRowVec X j * (jrColVec X j * (((uY j)⁻¹ : ℂˣ) : ℂ)) =
            (jrRowVec X j * jrColVec X j) * (((uY j)⁻¹ : ℂˣ) : ℂ) := by ring
        _ = (jrRowVec Y j * jrColVec Y j) * (((uY j)⁻¹ : ℂˣ) : ℂ) := by rw [hprod_eq j]
        _ = jrRowVec Y j * ((uY j : ℂ) * (((uY j)⁻¹ : ℂˣ) : ℂ)) := by
          rw [huY_val]
          ring
        _ = jrRowVec Y j * 1 := by rw [hunitY]
        _ = jrRowVec Y j := mul_one (jrRowVec Y j)
    · rw [hblk.2.2.2, hcorner]
  · rintro ⟨h, rfl⟩
    exact (haveMatchingJRInvariants_jrConjAct h X).1

/-! ### 4. Coarse Geometric Orbital Distributions and Coarse Relative Trace Matching -/

/-- Coarse geometric orbital decomposition on a test space $V$ over $\mathbb{C}$ indexed by a
finite active set of geometric classes with representatives in $M_{n+1}(\mathbb{C})$. -/
structure CoarseGeometricDistribution (n : ℕ) (O V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- Finite active support of coarse geometric equivalence classes. -/
  orbitSet : Finset O
  /-- Representative matrix $X_{\mathfrak{o}} \in M_{n+1}(\mathbb{C})$ of each geometric class. -/
  orbitRep : O → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  /-- Coarse orbital linear functional $I_{\mathfrak{o}} : V \to \mathbb{C}$. -/
  orbitalTerm : O → V →ₗ[ℂ] ℂ
  /-- Conjugate-duality or transpose test-space involution $f \mapsto f^\theta$. -/
  involution : V →ₗ[ℂ] V
/-- Total coarse geometric trace distribution
$I_{\mathrm{geom}}(f) = \sum_{\mathfrak{o}} I_{\mathfrak{o}}(f)$. -/
def coarseGeometricSum {n : ℕ} {O V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CoarseGeometricDistribution n O V) : V →ₗ[ℂ] ℂ :=
  ∑ o ∈ D.orbitSet, D.orbitalTerm o
/-- Termwise invariance of all active coarse orbital functionals under the test-space involution. -/
def IsInvolutionSymmetric {n : ℕ} {O V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CoarseGeometricDistribution n O V) : Prop :=
  ∀ o ∈ D.orbitSet, ∀ f : V, D.orbitalTerm o (D.involution f) = D.orbitalTerm o f
/-- Smooth Jacquet–Rallis orbital transfer between $D_1$ at $f_1$ and $D_2$ at $f_2$ along
$e : O_1 \simeq O_2$. -/
def IsSmoothOrbitalTransfer {n : ℕ} {O₁ V₁ O₂ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (D₁ : CoarseGeometricDistribution n O₁ V₁) (D₂ : CoarseGeometricDistribution n O₂ V₂)
    (e : O₁ ≃ O₂) (f₁ : V₁) (f₂ : V₂) : Prop :=
  (∀ o₁ : O₁, o₁ ∈ D₁.orbitSet ↔ e o₁ ∈ D₂.orbitSet) ∧
    (∀ o₁ ∈ D₁.orbitSet, HaveMatchingJRInvariants (D₁.orbitRep o₁) (D₂.orbitRep (e o₁))) ∧
    ∀ o₁ ∈ D₁.orbitSet, D₁.orbitalTerm o₁ f₁ = D₂.orbitalTerm (e o₁) f₂
/-- Pointwise evaluation formula for the total coarse geometric trace sum. -/
@[scoped simp]
theorem coarseGeometricSum_apply {n : ℕ} {O V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CoarseGeometricDistribution n O V) (f : V) :
    coarseGeometricSum D f = ∑ o ∈ D.orbitSet, D.orbitalTerm o f :=
  LinearMap.sum_apply D.orbitSet D.orbitalTerm f
/-- Involution symmetry of active orbital terms passes to the total coarse geometric sum. -/
theorem coarseGeometricSum_involution {n : ℕ} {O V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : CoarseGeometricDistribution n O V} (hsym : IsInvolutionSymmetric D) (f : V) :
    coarseGeometricSum D (D.involution f) = coarseGeometricSum D f := by
  rw [coarseGeometricSum_apply, coarseGeometricSum_apply]
  exact Finset.sum_congr rfl fun o ho => hsym o ho f
/-- Smooth orbital transfer implies exact equality of total coarse geometric sums together with
corner-scalar matching on every active geometric orbit. -/
theorem coarse_geometric_matching_of_transfer {n : ℕ} {O₁ V₁ O₂ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {D₁ : CoarseGeometricDistribution n O₁ V₁} {D₂ : CoarseGeometricDistribution n O₂ V₂}
    {e : O₁ ≃ O₂} {f₁ : V₁} {f₂ : V₂} (htrans : IsSmoothOrbitalTransfer D₁ D₂ e f₁ f₂) :
    coarseGeometricSum D₁ f₁ = coarseGeometricSum D₂ f₂ ∧
      ∀ o₁ ∈ D₁.orbitSet,
        jrCornerScalar (D₁.orbitRep o₁) = jrCornerScalar (D₂.orbitRep (e o₁)) := by
  refine ⟨?_, fun o₁ ho₁ => jrCornerScalar_eq_of_matching (htrans.2.1 o₁ ho₁)⟩
  rw [coarseGeometricSum_apply, coarseGeometricSum_apply]
  exact Finset.sum_equiv e htrans.1 fun o₁ ho₁ => htrans.2.2 o₁ ho₁
/-- Zydor–BPCZ coarse relative trace matching across all spectral classes: when general linear
and unitary coarse trace formulas share Satake parameters with distinct first Hecke eigenvalues
and smooth orbital transfer commutes with unramified Hecke polynomial multipliers, every coarse
spectral class satisfies $I_{\chi_i}^{\mathrm{GL}}(f_1) = I_{\chi_i}^{\mathrm{U}}(f_2)$ without
any supercuspidal support assumption. -/
theorem zydor_coarse_relative_trace_matching {n m k : ℕ} {O₁ V₁ O₂ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {E₁ : CoarseSpectralExpansion m k V₁} {E₂ : CoarseSpectralExpansion m k V₂}
    {D₁ : CoarseGeometricDistribution n O₁ V₁} {D₂ : CoarseGeometricDistribution n O₂ V₂}
    (heigen₁ : IsHeckeEigenExpansion E₁) (heigen₂ : IsHeckeEigenExpansion E₂)
    (hsatake : ∀ i : Fin k, SameSatakeClass (E₁.satakeParam i) (E₂.satakeParam i))
    (hinj : Function.Injective (fun i : Fin k => satakePowerTrace (E₁.satakeParam i) 1))
    (hspec₁ : totalCoarseTrace E₁ = coarseGeometricSum D₁)
    (hspec₂ : totalCoarseTrace E₂ = coarseGeometricSum D₂)
    {e : O₁ ≃ O₂} {f₁ : V₁} {f₂ : V₂}
    (htrans : ∀ M : Polynomial ℂ,
      IsSmoothOrbitalTransfer D₁ D₂ e (E₁.heckeAct M f₁) (E₂.heckeAct M f₂))
    (i₀ : Fin k) : E₁.classTrace i₀ f₁ = E₂.classTrace i₀ f₂ := by
  have htrace_eq : ∀ i : Fin k,
      satakePowerTrace (E₁.satakeParam i) 1 = satakePowerTrace (E₂.satakeParam i) 1 :=
    fun i => (satake_invariants_of_sameSatakeClass (hsatake i) 1).2
  have hinj₂ : Function.Injective (fun i : Fin k => satakePowerTrace (E₂.satakeParam i) 1) := by
    intro i j hij
    dsimp only at hij
    apply hinj
    dsimp only
    rw [htrace_eq i, htrace_eq j, hij]
  let v₁ : Fin k → ℂ := fun i => satakePowerTrace (E₁.satakeParam i) 1
  let v₂ : Fin k → ℂ := fun i => satakePowerTrace (E₂.satakeParam i) 1
  have hv_eq : v₁ = v₂ := funext htrace_eq
  let M : Polynomial ℂ := heckeProjectorPoly Finset.univ v₁ i₀
  have hiso₁ := coarse_class_isolation_by_hecke heigen₁ hinj i₀ f₁
  have hiso₂ := coarse_class_isolation_by_hecke heigen₂ hinj₂ i₀ f₂
  change totalCoarseTrace E₁ (E₁.heckeAct M f₁) = E₁.classTrace i₀ f₁ at hiso₁
  change totalCoarseTrace E₂ (E₂.heckeAct (heckeProjectorPoly Finset.univ v₂ i₀) f₂) =
    E₂.classTrace i₀ f₂ at hiso₂
  have hM₂ : heckeProjectorPoly Finset.univ v₂ i₀ = M := by
    dsimp only [M]
    rw [hv_eq]
  rw [hM₂] at hiso₂
  rw [← hiso₁, ← hiso₂, hspec₁, hspec₂]
  exact (coarse_geometric_matching_of_transfer (htrans M)).1

/-! ### 5. Higher-Rank Ground Realizations and Hypothesis-Sharpness Theorems -/

/-- Rank-$2$ ground realization of `TruncatedTraceFamily` on $\mathbb{C}^2$ with distinct
regularity thresholds $(1, 2)$ and non-constant bivariate linear polynomial expansion. -/
noncomputable def rankTwoTruncatedFamily : TruncatedTraceFamily 2 (Fin 2 → ℂ) where
  threshold := ![1, 2]
  polyMap :=
    { toFun := fun f =>
        MvPolynomial.C (2 * f 0 + 3 * f 1) + MvPolynomial.C (f 0) * MvPolynomial.X 0 +
          MvPolynomial.C (f 1) * MvPolynomial.X 1
      map_add' := fun f g => by
        simp only [Pi.add_apply, mul_add, map_add]
        ring
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul,
          map_mul, map_add]
        ring }
  truncEval T f := (2 * f 0 + 3 * f 1) + f 0 * (T 0 : ℂ) + f 1 * (T 1 : ℂ)
/-- Closed field-verification theorem exercising every field of `rankTwoTruncatedFamily`. -/
theorem rankTwoTruncatedFamily_fields :
    rankTwoTruncatedFamily.threshold 0 = 1 ∧ rankTwoTruncatedFamily.threshold 1 = 2 ∧
      MvPolynomial.constantCoeff (rankTwoTruncatedFamily.polyMap ![1, 2]) = 8 ∧
      rankTwoTruncatedFamily.truncEval ![3, 4] ![1, 2] = 19 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [rankTwoTruncatedFamily, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_mul, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    norm_num
  · norm_num [rankTwoTruncatedFamily]
/-- Rank-$3$ ground realization of `TruncatedTraceFamily` on $\mathbb{C}^3$ with distinct
regularity thresholds $(1, 2, 3)$ and trivariate polynomial truncation. -/
noncomputable def rankThreeTruncatedFamily : TruncatedTraceFamily 3 (Fin 3 → ℂ) where
  threshold := ![1, 2, 3]
  polyMap :=
    { toFun := fun f =>
        MvPolynomial.C (f 0 + 2 * f 1 + 4 * f 2) + MvPolynomial.C (f 0) * MvPolynomial.X 0 +
          MvPolynomial.C (f 1) * MvPolynomial.X 1 + MvPolynomial.C (f 2) * MvPolynomial.X 2
      map_add' := fun f g => by
        simp only [Pi.add_apply, mul_add, map_add]
        ring
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul,
          map_mul, map_add]
        ring }
  truncEval T f :=
    (f 0 + 2 * f 1 + 4 * f 2) + f 0 * (T 0 : ℂ) + f 1 * (T 1 : ℂ) + f 2 * (T 2 : ℂ)
/-- Closed field-verification theorem exercising every field of `rankThreeTruncatedFamily`. -/
theorem rankThreeTruncatedFamily_fields :
    rankThreeTruncatedFamily.threshold 2 = 3 ∧
      MvPolynomial.constantCoeff (rankThreeTruncatedFamily.polyMap ![1, 1, 1]) = 7 ∧
      rankThreeTruncatedFamily.truncEval ![2, 3, 4] ![1, 1, 1] = 16 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [rankThreeTruncatedFamily, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, map_add, map_mul, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X]
    norm_num
  · norm_num [rankThreeTruncatedFamily]
/-- Both concrete rank-$2$ and rank-$3$ truncated trace families are asymptotically polynomial
with strictly positive chamber thresholds and satisfy obtuse-cone shift dominance. -/
theorem truncatedFamilies_asymptotic :
    IsAsymptoticallyPolynomial rankTwoTruncatedFamily ∧
      IsAsymptoticallyPolynomial rankThreeTruncatedFamily ∧
      IsPositiveChamber rankTwoTruncatedFamily.threshold ∧
      IsDominantShift ({0} : Finset (Fin 2)) (![3, 5] : Fin 2 → ℝ)
        rankTwoTruncatedFamily.threshold := by
  refine ⟨fun T _hT f => ?_, fun T _hT f => ?_, fun i => ?_, fun i hi => ?_⟩
  · simp only [rankTwoTruncatedFamily, chamberEvalVec, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  · simp only [rankThreeTruncatedFamily, chamberEvalVec, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  · fin_cases i
    · norm_num [rankTwoTruncatedFamily]
    · norm_num [rankTwoTruncatedFamily]
  · fin_cases i
    · exact False.elim (hi (Finset.mem_singleton_self 0))
    · norm_num [rankTwoTruncatedFamily]
/-- Rank-$2$ coarse spectral expansion with $2$ distinct Satake parameter pairs $(2, 3)$ and
$(1, 5)$ having distinct first Hecke traces $5$ and $6$. -/
def rankTwoCoarseExpansion : CoarseSpectralExpansion 2 2 (Fin 2 → ℂ) where
  satakeParam := ![![2, 3], ![1, 5]]
  heckeAct M :=
    { toFun := fun f i => M.eval (satakePowerTrace (![![(2 : ℂ), 3], ![1, 5]] i) 1) * f i
      map_add' := fun f g => funext fun i => by simp only [Pi.add_apply, mul_add]
      map_smul' := fun c f => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  classTrace i :=
    { toFun := fun f => ((i.val : ℂ) + 1) * f i
      map_add' := fun f g => by simp only [Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
/-- Closed field-verification theorem exercising every field of `rankTwoCoarseExpansion`. -/
theorem rankTwoCoarseExpansion_fields :
    satakePowerTrace (rankTwoCoarseExpansion.satakeParam 0) 1 = 5 ∧
      satakePowerTrace (rankTwoCoarseExpansion.satakeParam 1) 1 = 6 ∧
      rankTwoCoarseExpansion.heckeAct Polynomial.X ![1, 1] 0 = 5 ∧
      rankTwoCoarseExpansion.classTrace 1 ![3, 4] = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [rankTwoCoarseExpansion, satakePowerTrace, Fin.sum_univ_two]
  · norm_num [rankTwoCoarseExpansion, satakePowerTrace, Fin.sum_univ_two]
  · norm_num [rankTwoCoarseExpansion, satakePowerTrace, Fin.sum_univ_two]
  · norm_num [rankTwoCoarseExpansion]
/-- Rank-$3$ coarse spectral expansion with $3$ Satake triples $(1, 2, 3)$, $(1, 3, 5)$, and
$(2, 4, 6)$ having pairwise distinct first Hecke traces $6, 9, 12$. -/
def rankThreeCoarseExpansion : CoarseSpectralExpansion 3 3 (Fin 3 → ℂ) where
  satakeParam := ![![1, 2, 3], ![1, 3, 5], ![2, 4, 6]]
  heckeAct M :=
    { toFun := fun f i =>
        M.eval (satakePowerTrace (![![(1 : ℂ), 2, 3], ![1, 3, 5], ![2, 4, 6]] i) 1) * f i
      map_add' := fun f g => funext fun i => by simp only [Pi.add_apply, mul_add]
      map_smul' := fun c f => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  classTrace i :=
    { toFun := fun f => ((i.val : ℂ) + 1) * f i
      map_add' := fun f g => by simp only [Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
/-- Closed field-verification theorem exercising every field of `rankThreeCoarseExpansion`. -/
theorem rankThreeCoarseExpansion_fields :
    satakePowerTrace (rankThreeCoarseExpansion.satakeParam 0) 1 = 6 ∧
      satakePowerTrace (rankThreeCoarseExpansion.satakeParam 2) 1 = 12 ∧
      rankThreeCoarseExpansion.heckeAct Polynomial.X ![1, 1, 1] 1 = 9 ∧
      rankThreeCoarseExpansion.classTrace 2 ![1, 2, 5] = 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [rankThreeCoarseExpansion, satakePowerTrace, Fin.sum_univ_three]
  · norm_num [rankThreeCoarseExpansion, satakePowerTrace, Fin.sum_univ_three]
  · norm_num [rankThreeCoarseExpansion, satakePowerTrace, Fin.sum_univ_three]
  · norm_num [rankThreeCoarseExpansion]
/-- Both concrete rank-$2$ and rank-$3$ coarse spectral expansions satisfy Hecke eigenvalue
compatibility, and transposed Satake pairs lie in the same Weyl orbit. -/
theorem coarseExpansions_eigen :
    IsHeckeEigenExpansion rankTwoCoarseExpansion ∧
      IsHeckeEigenExpansion rankThreeCoarseExpansion ∧
      SameSatakeClass (![(2 : ℂ), 3] : Fin 2 → ℂ) ![3, 2] := by
  refine ⟨fun i M f => ?_, fun i M f => ?_, ⟨Equiv.swap 0 1, funext fun i => ?_⟩⟩
  · simp only [rankTwoCoarseExpansion, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · simp only [rankThreeCoarseExpansion, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · fin_cases i
    · rfl
    · rfl
/-- Rank-$2$ coarse geometric distribution with two regular non-scalar $3 \times 3$ Hermitian
representatives and coordinate-swap involution on $\mathbb{C}^2$. -/
def rankTwoGeometricDist : CoarseGeometricDistribution 2 (Fin 2) (Fin 2 → ℂ) where
  orbitSet := Finset.univ
  orbitRep o i j :=
    if i = j then ((o.val + i.val + 1 : ℕ) : ℂ) else if i = 2 ∨ j = 2 then 1 else 0
  orbitalTerm o :=
    { toFun := fun f => ((o.val : ℂ) + 1) * (f 0 + f 1)
      map_add' := fun f g => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  involution := LinearMap.funLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
/-- Closed field-verification theorem exercising every field of `rankTwoGeometricDist`. -/
theorem rankTwoGeometricDist_fields :
    rankTwoGeometricDist.orbitSet.card = 2 ∧
      jrCornerScalar (rankTwoGeometricDist.orbitRep 0) = 3 ∧
      rankTwoGeometricDist.orbitalTerm 1 ![2, 3] = 10 ∧
      rankTwoGeometricDist.involution ![4, 7] 0 = 7 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [rankTwoGeometricDist, Finset.card_univ, Fintype.card_fin]
  · norm_num [rankTwoGeometricDist, jrCornerScalar, Fin.last]
  · norm_num [rankTwoGeometricDist]
/-- Rank-$3$ coarse geometric distribution with three regular non-scalar $4 \times 4$
representatives and coordinate-swap involution on $\mathbb{C}^3$. -/
def rankThreeGeometricDist : CoarseGeometricDistribution 3 (Fin 3) (Fin 3 → ℂ) where
  orbitSet := Finset.univ
  orbitRep o i j :=
    if i = j then ((o.val + i.val + 1 : ℕ) : ℂ) else if i = 3 ∨ j = 3 then 1 else 0
  orbitalTerm o :=
    { toFun := fun f => ((o.val : ℂ) + 1) * (f 0 + f 1 + f 2)
      map_add' := fun f g => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  involution := LinearMap.funLeft ℂ ℂ (Equiv.swap (0 : Fin 3) 2)
/-- Closed field-verification theorem exercising every field of `rankThreeGeometricDist`. -/
theorem rankThreeGeometricDist_fields :
    rankThreeGeometricDist.orbitSet.card = 3 ∧
      jrCornerScalar (rankThreeGeometricDist.orbitRep 2) = 6 ∧
      rankThreeGeometricDist.orbitalTerm 2 ![1, 2, 3] = 18 ∧
      rankThreeGeometricDist.involution ![2, 5, 9] 0 = 9 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [rankThreeGeometricDist, Finset.card_univ, Fintype.card_fin]
  · norm_num [rankThreeGeometricDist, jrCornerScalar, Fin.last]
  · norm_num [rankThreeGeometricDist]
/-- Determinant evaluation of the $2 \times 2$ Krylov controllability matrix on the primary
rank-$2$ regular geometric representative. -/
theorem jrKrylovMatrix_rankTwo_det :
    (jrKrylovMatrix (rankTwoGeometricDist.orbitRep 0)).det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [jrKrylovMatrix, jrTopBlock, jrColVec, rankTwoGeometricDist, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.last]
/-- Involution symmetry, regular Jacquet–Rallis cyclicity, and non-identity smooth orbital
transfer on the concrete rank-$2$ and rank-$3$ geometric distributions. -/
theorem geometricDists_cyclic_and_symmetric :
    IsInvolutionSymmetric rankTwoGeometricDist ∧
      IsInvolutionSymmetric rankThreeGeometricDist ∧
      IsJRCyclic (rankTwoGeometricDist.orbitRep 0) ∧
      IsSmoothOrbitalTransfer rankTwoGeometricDist rankTwoGeometricDist
        (Equiv.refl (Fin 2)) ![1, 2] ![2, 1] := by
  refine ⟨fun o _ho f => ?_, fun o _ho f => ?_, ?_, ?_⟩
  · simp only [rankTwoGeometricDist, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · have hswap1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
    simp only [rankThreeGeometricDist, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.swap_apply_left, Equiv.swap_apply_right, hswap1]
    ring
  · have hsym : (rankTwoGeometricDist.orbitRep 0).transpose = rankTwoGeometricDist.orbitRep 0 := by
      ext i j
      change rankTwoGeometricDist.orbitRep 0 j i = rankTwoGeometricDist.orbitRep 0 i j
      dsimp only [rankTwoGeometricDist]
      by_cases hij : j = i
      · subst hij
        rfl
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        by_cases h₂ : j = 2 ∨ i = 2
        · have h₂' : i = 2 ∨ j = 2 := h₂.symm
          simp only [h₂, h₂', ↓reduceIte]
        · have h₂' : ¬ (i = 2 ∨ j = 2) := fun hc => h₂ hc.symm
          simp only [h₂, h₂', ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [jrKrylovMatrix_rankTwo_det]
      exact isUnit_one
    · rw [hsym, jrKrylovMatrix_rankTwo_det]
      exact isUnit_one
  · refine ⟨fun _o => Iff.rfl, fun _o _ho => ⟨rfl, rfl, fun _k => rfl⟩, fun o _ho => ?_⟩
    simp only [Equiv.refl_apply, rankTwoGeometricDist, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
/-- Sharpness of infinite chamber sampling: on any finite subset $S \subset \mathbb{R}_{> 0}$ of
the positive chamber, there exist polynomials $P, Q \in \mathbb{C}[X]$ agreeing on all $t \in S$
whose constant terms at $T = 0$ are distinct. -/
theorem sharpness_constant_term_finite_chamber (S : Finset ℝ) (hpos : ∀ t ∈ S, 0 < t) :
    ∃ P Q : Polynomial ℂ,
      (∀ t ∈ S, P.eval (t : ℂ) = Q.eval (t : ℂ)) ∧ P.eval 0 ≠ Q.eval 0 := by
  refine ⟨0, ∏ t ∈ S, (Polynomial.X - Polynomial.C (t : ℂ)), fun t₀ ht₀ => ?_, ?_⟩
  · rw [Polynomial.eval_zero, Polynomial.eval_prod]
    symm
    refine Finset.prod_eq_zero ht₀ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  · rw [Polynomial.eval_zero, Polynomial.eval_prod]
    intro hzero
    have hprod_ne : (∏ t ∈ S, (Polynomial.X - Polynomial.C (t : ℂ)).eval 0) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro t ht
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        neg_ne_zero, Complex.ofReal_ne_zero]
      exact ne_of_gt (hpos t ht)
    exact hprod_ne hzero.symm
/-- Sharpness of the asymptotic polynomiality hypothesis: without `IsAsymptoticallyPolynomial`,
two truncated trace families can share the exact same `truncEval` values across the entire open
positive chamber while assigning distinct regularized traces. -/
theorem sharpness_constant_term_nonpolynomial :
    ∃ F₁ F₂ : TruncatedTraceFamily 2 (Fin 2 → ℂ),
      IsAsymptoticallyPolynomial F₁ ∧ ¬ IsAsymptoticallyPolynomial F₂ ∧
        (∀ T : Fin 2 → ℝ, IsPositiveChamber T →
          ∀ f : Fin 2 → ℂ, F₁.truncEval T f = F₂.truncEval T f) ∧
        regularizedTrace F₁ ≠ regularizedTrace F₂ := by
  let F₂ : TruncatedTraceFamily 2 (Fin 2 → ℂ) :=
    { threshold := rankTwoTruncatedFamily.threshold
      polyMap := 0
      truncEval := rankTwoTruncatedFamily.truncEval }
  refine ⟨rankTwoTruncatedFamily, F₂, truncatedFamilies_asymptotic.1, ?_,
    fun _T _hpos _f => rfl, ?_⟩
  · intro hF₂
    have hev := hF₂ ![2, 3] (fun i => by
      fin_cases i
      · norm_num [F₂, rankTwoTruncatedFamily]
      · norm_num [F₂, rankTwoTruncatedFamily]) ![1, 0]
    norm_num [F₂, rankTwoTruncatedFamily] at hev
  · intro hreg
    have hval := LinearMap.congr_fun hreg ![1, 0]
    simp only [regularizedTrace_apply, F₂, rankTwoTruncatedFamily, LinearMap.zero_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      map_add, map_mul, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X] at hval
    norm_num at hval
/-- Sharpness of Satake separation (coarse-class indistinguishability): when two classes share
Weyl-equivalent Satake parameters $(2, 3)$ and $(3, 2)$, every polynomial Hecke multiplier
$M \in \mathbb{C}[X]$ annihilates the total coarse trace at $f_0 = (1, -1)$ even though the
individual component trace $I_{\chi_0}(f_0)$ is nonzero. -/
theorem sharpness_hecke_separation_shared_satake :
    ∃ (E : CoarseSpectralExpansion 2 2 (Fin 2 → ℂ)) (f₀ : Fin 2 → ℂ),
      SameSatakeClass (E.satakeParam 0) (E.satakeParam 1) ∧ IsHeckeEigenExpansion E ∧
        (∀ M : Polynomial ℂ, totalCoarseTrace E (E.heckeAct M f₀) = 0) ∧
        E.classTrace 0 f₀ ≠ 0 := by
  let E : CoarseSpectralExpansion 2 2 (Fin 2 → ℂ) :=
    { satakeParam := ![![2, 3], ![3, 2]]
      heckeAct := fun M =>
        { toFun := fun f i => M.eval 5 * f i
          map_add' := fun f g => funext fun i => by simp only [Pi.add_apply, mul_add]
          map_smul' := fun c f => funext fun i => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      classTrace := fun i => LinearMap.proj i }
  refine ⟨E, ![1, -1], coarseExpansions_eigen.2.2, fun i M f => ?_, fun M => ?_, ?_⟩
  · fin_cases i
    · norm_num [E, satakePowerTrace, Fin.sum_univ_two]
    · norm_num [E, satakePowerTrace, Fin.sum_univ_two]
  · rw [totalCoarseTrace_apply, Fin.sum_univ_two]
    simp only [E, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · norm_num [E]
/-- Sharpness of full-orbit transfer matching: if orbital integral equality holds on orbit $0$
and Jacquet–Rallis matrix invariants match on all active orbits, a discrepancy on orbit $1$
alone breaks equality of the coarse geometric trace sums. -/
theorem sharpness_coarse_matching_broken_transfer :
    ∃ D₂ : CoarseGeometricDistribution 2 (Fin 2) (Fin 2 → ℂ),
      (∀ o ∈ rankTwoGeometricDist.orbitSet,
        HaveMatchingJRInvariants (rankTwoGeometricDist.orbitRep o) (D₂.orbitRep o)) ∧
        rankTwoGeometricDist.orbitalTerm 0 ![1, 0] = D₂.orbitalTerm 0 ![1, 0] ∧
        coarseGeometricSum rankTwoGeometricDist ![1, 0] ≠ coarseGeometricSum D₂ ![1, 0] := by
  let D₂ : CoarseGeometricDistribution 2 (Fin 2) (Fin 2 → ℂ) :=
    { orbitSet := Finset.univ
      orbitRep := rankTwoGeometricDist.orbitRep
      orbitalTerm := fun o =>
        { toFun := fun f => ((o.val : ℂ) + 1) * f 0 + (o.val : ℂ) * f 0
          map_add' := fun f g => by
            simp only [Pi.add_apply]
            ring
          map_smul' := fun c f => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      involution := rankTwoGeometricDist.involution }
  refine ⟨D₂, fun _o _ho => ⟨rfl, rfl, fun _k => rfl⟩, ?_, ?_⟩
  · norm_num [D₂, rankTwoGeometricDist]
  · rw [coarseGeometricSum_apply, coarseGeometricSum_apply]
    change (∑ o : Fin 2, rankTwoGeometricDist.orbitalTerm o ![1, 0]) ≠
      ∑ o : Fin 2, D₂.orbitalTerm o ![1, 0]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [D₂, rankTwoGeometricDist]
/-- Sharpness of restricting conjugation to $\iota(\mathrm{GL}_n) \subseteq \mathrm{GL}_{n+1}$:
there exists $g \in \mathrm{GL}_3(\mathbb{C})$ preserving the ambient characteristic polynomial
of a $3 \times 3$ matrix $X_0$ while changing its top-left $2 \times 2$ block characteristic
polynomial. -/
theorem sharpness_jrBlockCharPoly_ambient_conj :
    ∃ g : Matrix.GeneralLinearGroup (Fin 3) ℂ,
      let X₀ := Matrix.diagonal ![(1 : ℂ), 2, 5]
      (g.val * X₀ * g.inv).charpoly = X₀.charpoly ∧
        jrBlockCharPoly (g.val * X₀ * g.inv) ≠ jrBlockCharPoly X₀ := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let P : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if σ i = j then 1 else 0
  have hP_sq : P * P = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply]
    have hσ : σ (σ i) = i := Equiv.swap_apply_self 1 2 i
    rw [hσ]
  let g : Matrix.GeneralLinearGroup (Fin 3) ℂ :=
    { val := P, inv := P, val_inv := hP_sq, inv_val := hP_sq }
  refine ⟨g, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, g.inv_val, one_mul]
  · intro heq
    let d₀ : Fin 3 → ℂ := ![(1 : ℂ), 2, 5]
    let X₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal d₀
    have hPX : ∀ k r : Fin 3, (P * X₀) k r = if σ k = r then d₀ r else 0 := by
      intro k r
      dsimp only [X₀]
      rw [Matrix.mul_diagonal]
      simp only [P, ite_mul, one_mul, zero_mul]
    have hPXP : P * X₀ * P = Matrix.diagonal (fun k => d₀ (σ k)) := by
      ext k l
      rw [Matrix.mul_apply]
      simp only [hPX, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hσ : σ (σ k) = k := Equiv.swap_apply_self 1 2 k
      simp only [P, hσ, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply]
    have htr := congrArg Polynomial.nextCoeff heq
    have htr₁ := Matrix.trace_eq_neg_charpoly_nextCoeff (jrTopBlock (P * X₀ * P))
    have htr₂ := Matrix.trace_eq_neg_charpoly_nextCoeff (jrTopBlock X₀)
    change (jrTopBlock (P * X₀ * P)).charpoly.nextCoeff = (jrTopBlock X₀).charpoly.nextCoeff at htr
    have htrace_eq : (jrTopBlock (P * X₀ * P)).trace = (jrTopBlock X₀).trace := by
      rw [htr₁, htr₂, htr]
    rw [hPXP, Matrix.trace_fin_two, Matrix.trace_fin_two] at htrace_eq
    have hσ0 : σ 0 = 0 := rfl
    have hσ1 : σ 1 = 2 := rfl
    simp only [jrTopBlock, X₀, Fin.castSucc_zero, Fin.castSucc_one, Matrix.diagonal_apply_eq,
      hσ0, hσ1] at htrace_eq
    norm_num [d₀] at htrace_eq

end NumberTheory.Automorphic.ZydorTruncatedTrace
