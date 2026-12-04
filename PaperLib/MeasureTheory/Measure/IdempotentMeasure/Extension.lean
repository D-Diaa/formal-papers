module

public import PaperLib.MeasureTheory.Measure.IdempotentMeasure.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Upper Semicontinuous Envelopes, Idempotent Integrals, and Set Idempotent Measures

This module extends the functional-analytic theory of idempotent (Maslov) measures over the
max-plus semiring $\mathbb{R}_{\max} = \mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`) to
exponentially bounded functions, upper semicontinuous envelopes, maximal idempotent integrals, and
regular set-valued idempotent measures, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.IsIdempotentBounded`: exponential boundedness for functions
  $X \to \mathbb{R}_{\max}$.
- `PaperLib.MeasureTheory.idempotentSupExpDist`: supremum exponential distance $\rho_\infty$ on
  functions $X \to \mathbb{R}_{\max}$.
- `PaperLib.MeasureTheory.uscEnvelope`: upper semicontinuous envelope $\lambda^{\mathrm{usc}}$
  of a function $\lambda : X \to \mathbb{R}_{\max}$.
- `PaperLib.MeasureTheory.idempotentIntegral`: maximal idempotent (Maslov) integral
  $\hat{m}_\lambda(h) = \sup_{x \in X} (\lambda(x) + h(x))$.
- `PaperLib.MeasureTheory.idempotentIndicator`: max-plus indicator $\chi_A$ taking value $0$ on $A$
  and $\bot = -\infty$ outside $A$.
- `PaperLib.MeasureTheory.setIdempotentMeasure`: set-valued idempotent measure
  $m_\lambda(A) = \hat{m}_\lambda(\chi_A)$.

## Main results

- **Exponential-bounded functions $\mathcal{B}(X, \mathbb{R}_{\max})$ and supremum exponential
  distance**:
  `PaperLib.MeasureTheory.isIdempotentBounded_iff_bddAbove`,
  `PaperLib.MeasureTheory.idempotentSupExpDist_triangle`,
  `PaperLib.MeasureTheory.idempotentSupExpDist_eq_zero_iff`,
  `PaperLib.MeasureTheory.isIdempotentBounded_iff_supExpDist_bot`,
  `PaperLib.MeasureTheory.IsIdempotentBounded.sup`,
  `PaperLib.MeasureTheory.IsIdempotentBounded.const_add`,
  `PaperLib.MeasureTheory.IsIdempotentBounded.add`,
  `PaperLib.MeasureTheory.isIdempotentBounded_continuousMap`,
  `PaperLib.MeasureTheory.isIdempotentBounded_of_upperSemicontinuous`.
- **Upper semicontinuous envelope $\lambda^{\mathrm{usc}}$**:
  `PaperLib.MeasureTheory.le_uscEnvelope`,
  `PaperLib.MeasureTheory.uscEnvelope_le_of_le`,
  `PaperLib.MeasureTheory.bddAbove_range_uscEnvelope`,
  `PaperLib.MeasureTheory.isIdempotentBounded_uscEnvelope`,
  `PaperLib.MeasureTheory.upperSemicontinuous_uscEnvelope`,
  `PaperLib.MeasureTheory.isMaslovDensity_uscEnvelope`,
  `PaperLib.MeasureTheory.uscEnvelope_mono`,
  `PaperLib.MeasureTheory.uscEnvelope_idem`,
  `PaperLib.MeasureTheory.uscEnvelope_eq_self`,
  `PaperLib.MeasureTheory.uscEnvelope_le_of_upperSemicontinuous`.
- **Envelope characterization of induced functionals**:
  `PaperLib.MeasureTheory.le_coe_iff_idempotentFunctional_neg_le_zero`,
  `PaperLib.MeasureTheory.idempotentFunctional_uscEnvelope`,
  `PaperLib.MeasureTheory.uscEnvelope_le_iff_idempotentFunctional_le`,
  `PaperLib.MeasureTheory.uscEnvelope_eq_iff_idempotentFunctional_eq`,
  `PaperLib.MeasureTheory.le_of_idempotentFunctional_eq_of_upperSemicontinuous`,
  `PaperLib.MeasureTheory.eq_of_idempotentFunctional_eq_of_upperSemicontinuous`.
- **Maximal extension / idempotent integral $\hat{m}_\lambda$**:
  `PaperLib.MeasureTheory.idempotentIntegral_coe_continuous`,
  `PaperLib.MeasureTheory.idempotentIntegral_const_add`,
  `PaperLib.MeasureTheory.idempotentIntegral_sup`,
  `PaperLib.MeasureTheory.idempotentIntegral_mono_right`,
  `PaperLib.MeasureTheory.idempotentIntegral_mono_left`,
  `PaperLib.MeasureTheory.idempotentIntegral_le_of_idempotentFunctional_eq`.
- **Max-plus indicators, set idempotent measures, and regularity**:
  `PaperLib.MeasureTheory.uscEnvelope_idempotentIndicator`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_eq_sSup_image`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_empty`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_singleton`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_univ`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_union`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_mono`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_iUnion`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_le_of_idempotentFunctional_eq`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_inner_regular`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_outer_regular`,
  `PaperLib.MeasureTheory.setIdempotentMeasure_iInter_of_antitone_isCompact`.

## References

- V. N. Kolokol'tsov and V. P. Maslov, *Idempotent analysis as a tool of control theory and optimal
  synthesis. I*, Functional Analysis and Its Applications (1989), `doi:10.1007/bf01078568`.
- V. N. Kolokol'tsov and V. P. Maslov, *Idempotent analysis and its applications*, Kluwer Academic
  Publishers, Dordrecht (1997), ISBN `0-7923-4500-2`.
- V. P. Maslov and S. N. Samborskiĭ, *Idempotent Analysis*, American Mathematical Society,
  Providence (1992), `doi:10.1090/advsov/013`.
- M. Akian, *Densities of idempotent measures and large deviations*, Transactions of the American
  Mathematical Society (1999), `doi:10.1090/s0002-9947-99-02153-4`.

## Tags

idempotent measure, Maslov measure, upper semicontinuous envelope, idempotent integral,
set idempotent measure, regularity
-/

public section

open Filter Set Topology

namespace PaperLib.MeasureTheory

/-! ### Private Order and Boundedness Utilities -/

private lemma withBot_le_of_forall_lt_coe {a b : WithBot ℝ}
    (h : ∀ c : ℝ, b < (c : WithBot ℝ) → a ≤ (c : WithBot ℝ)) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe r =>
    cases b with
    | bot =>
      have hlt : (r : WithBot ℝ) ≤ ((r - 1 : ℝ) : WithBot ℝ) := h (r - 1) (WithBot.bot_lt_coe _)
      rw [WithBot.coe_le_coe] at hlt
      linarith
    | coe s =>
      rw [WithBot.coe_le_coe]
      refine le_of_forall_gt_imp_ge_of_dense fun c hsc ↦ ?_
      exact WithBot.coe_le_coe.mp (h c (WithBot.coe_lt_coe.mpr hsc))

private lemma bddAbove_exists_coe {X : Type*} {f : X → WithBot ℝ}
    (hf : BddAbove (Set.range f)) :
    ∃ M : ℝ, ∀ x : X, f x ≤ (M : WithBot ℝ) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨b.unbotD 0, fun x ↦ (hb (Set.mem_range_self x)).trans ?_⟩
  cases b <;> simp

private lemma bddAbove_range_add {X : Type*} {f g : X → WithBot ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) :
    BddAbove (Set.range fun x ↦ f x + g x) := by
  obtain ⟨b₁, hb₁⟩ := hf
  obtain ⟨b₂, hb₂⟩ := hg
  refine ⟨b₁ + b₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact add_le_add (hb₁ (Set.mem_range_self x)) (hb₂ (Set.mem_range_self x))

private lemma bddAbove_range_add_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {lam : X → WithBot ℝ} (hlam : BddAbove (Set.range lam)) (h : C(X, ℝ)) :
    BddAbove (Set.range fun x ↦ lam x + (h x : WithBot ℝ)) := by
  refine bddAbove_range_add hlam ⟨(‖h‖ : WithBot ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact WithBot.coe_le_coe.mpr (ContinuousMap.apply_le_norm h x)

/-! ### Section 1: Exponential-Bounded Functions $\mathcal{B}(X, \mathbb{R}_{\max})$ -/

section IdempotentBounded

/-- Exponential boundedness for functions $f : X \to \mathbb{R}_{\max}$: there exists $K > 0$
such that $\exp(f(x)) \le K$ for all $x \in X$. -/
def IsIdempotentBounded {X : Type*} (f : X → WithBot ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : X, expWithBot (f x) ≤ K

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsIdempotentBounded`. -/
lemma isIdempotentBounded_def {X : Type*} (f : X → WithBot ℝ) :
    IsIdempotentBounded f = (∃ K : ℝ, 0 < K ∧ ∀ x : X, expWithBot (f x) ≤ K) := by rfl

lemma isIdempotentBounded_iff {X : Type*} {f : X → WithBot ℝ} :
    IsIdempotentBounded f ↔ ∃ K : ℝ, 0 < K ∧ ∀ x : X, expWithBot (f x) ≤ K := Iff.rfl

/-- Exponential boundedness in $\mathbb{R}_{\max}$ is equivalent to having bounded-above range in
`WithBot ℝ`. -/
theorem isIdempotentBounded_iff_bddAbove {X : Type*} {f : X → WithBot ℝ} :
    IsIdempotentBounded f ↔ BddAbove (Set.range f) := by
  constructor
  · rintro ⟨K, hK, hle⟩
    refine ⟨(Real.log K : WithBot ℝ), ?_⟩
    rintro _ ⟨x, rfl⟩
    cases hfx : f x with
    | bot => exact bot_le
    | coe r =>
      have hrx : Real.exp r ≤ K := by simpa [hfx] using hle x
      rw [WithBot.coe_le_coe]
      exact Real.exp_le_exp.mp (hrx.trans_eq (Real.exp_log hK).symm)
  · intro hbdd
    obtain ⟨M, hM⟩ := bddAbove_exists_coe hbdd
    refine ⟨Real.exp M, Real.exp_pos M, fun x ↦ ?_⟩
    exact (expWithBot_mono (hM x)).trans_eq (expWithBot_coe M)

@[simp, grind =]
lemma idempotentExpDist_bot (a : WithBot ℝ) : idempotentExpDist a ⊥ = expWithBot a := by
  rw [idempotentExpDist_def, expWithBot_bot, sub_zero, abs_of_nonneg (expWithBot_nonneg a)]

/-- Supremum exponential distance $\rho_\infty(f, g) = \sup_{x \in X} |\exp(f(x)) - \exp(g(x))|$
on functions $f, g : X \to \mathbb{R}_{\max}$. -/
noncomputable def idempotentSupExpDist {X : Type*} (f g : X → WithBot ℝ) : ℝ :=
  sSup (Set.range fun x ↦ idempotentExpDist (f x) (g x))

/-- Definitional unfolding of `PaperLib.MeasureTheory.idempotentSupExpDist`. -/
lemma idempotentSupExpDist_def {X : Type*} (f g : X → WithBot ℝ) :
    idempotentSupExpDist f g = sSup (Set.range fun x ↦ idempotentExpDist (f x) (g x)) := by rfl

/-- Nonnegativity of `idempotentSupExpDist`. -/
lemma idempotentSupExpDist_nonneg {X : Type*} (f g : X → WithBot ℝ) :
    0 ≤ idempotentSupExpDist f g :=
  Real.sSup_nonneg <| by
    rintro _ ⟨x, rfl⟩
    exact idempotentExpDist_nonneg (f x) (g x)

@[simp, grind =]
lemma idempotentSupExpDist_self {X : Type*} (f : X → WithBot ℝ) :
    idempotentSupExpDist f f = 0 := by
  refine le_antisymm ?_ (idempotentSupExpDist_nonneg f f)
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨x, rfl⟩
  simp

/-- Symmetry of `idempotentSupExpDist`. -/
lemma idempotentSupExpDist_comm {X : Type*} (f g : X → WithBot ℝ) :
    idempotentSupExpDist f g = idempotentSupExpDist g f := by
  simp only [idempotentSupExpDist_def, idempotentExpDist_comm]

/-- For exponentially bounded functions, the pointwise exponential distances are bounded above. -/
lemma bddAbove_range_idempotentExpDist {X : Type*} {f g : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (hg : IsIdempotentBounded g) :
    BddAbove (Set.range fun x ↦ idempotentExpDist (f x) (g x)) := by
  obtain ⟨K₁, -, hK₁⟩ := hf
  obtain ⟨K₂, -, hK₂⟩ := hg
  refine ⟨K₁ + K₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [idempotentExpDist_def]
  have h1 : 0 ≤ expWithBot (f x) := expWithBot_nonneg (f x)
  have h2 : 0 ≤ expWithBot (g x) := expWithBot_nonneg (g x)
  calc
    |expWithBot (f x) - expWithBot (g x)|
      ≤ |expWithBot (f x)| + |expWithBot (g x)| := abs_sub _ _
    _ = expWithBot (f x) + expWithBot (g x) := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ K₁ + K₂ := add_le_add (hK₁ x) (hK₂ x)

/-- Each pointwise exponential distance is bounded by `idempotentSupExpDist` for exponentially
bounded functions. -/
lemma idempotentExpDist_le_idempotentSupExpDist {X : Type*} {f g : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (hg : IsIdempotentBounded g) (x : X) :
    idempotentExpDist (f x) (g x) ≤ idempotentSupExpDist f g :=
  le_csSup (bddAbove_range_idempotentExpDist hf hg) (Set.mem_range_self x)

/-- Upper bound criterion for `idempotentSupExpDist`. -/
lemma idempotentSupExpDist_le {X : Type*} {f g : X → WithBot ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : X, idempotentExpDist (f x) (g x) ≤ C) :
    idempotentSupExpDist f g ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC

/-- Triangle inequality for `idempotentSupExpDist` on exponentially bounded functions. -/
theorem idempotentSupExpDist_triangle {X : Type*} {f g h : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (hg : IsIdempotentBounded g) (hh : IsIdempotentBounded h) :
    idempotentSupExpDist f h ≤ idempotentSupExpDist f g + idempotentSupExpDist g h := by
  refine idempotentSupExpDist_le
    (add_nonneg (idempotentSupExpDist_nonneg f g) (idempotentSupExpDist_nonneg g h)) fun x ↦ ?_
  calc
    idempotentExpDist (f x) (h x)
      ≤ idempotentExpDist (f x) (g x) + idempotentExpDist (g x) (h x) :=
        idempotentExpDist_triangle (f x) (g x) (h x)
    _ ≤ idempotentSupExpDist f g + idempotentSupExpDist g h :=
        add_le_add (idempotentExpDist_le_idempotentSupExpDist hf hg x)
          (idempotentExpDist_le_idempotentSupExpDist hg hh x)

/-- Definiteness of `idempotentSupExpDist` on exponentially bounded functions:
$\rho_\infty(f, g) = 0 \iff f = g$. -/
theorem idempotentSupExpDist_eq_zero_iff {X : Type*} {f g : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (hg : IsIdempotentBounded g) :
    idempotentSupExpDist f g = 0 ↔ f = g := by
  constructor
  · intro h0
    ext x
    have hle : idempotentExpDist (f x) (g x) ≤ 0 :=
      (idempotentExpDist_le_idempotentSupExpDist hf hg x).trans_eq h0
    exact idempotentExpDist_eq_zero_iff.mp (le_antisymm hle (idempotentExpDist_nonneg _ _))
  · rintro rfl
    exact idempotentSupExpDist_self f

/-- Exponential boundedness is equivalent to boundedness above of the pointwise exponential
distances to the constant $-\infty$ function. -/
theorem isIdempotentBounded_iff_bddAbove_expDist_bot {X : Type*} {f : X → WithBot ℝ} :
    IsIdempotentBounded f ↔ BddAbove (Set.range fun x ↦ idempotentExpDist (f x) ⊥) := by
  simp only [idempotentExpDist_bot, isIdempotentBounded_iff]
  constructor
  · rintro ⟨K, -, hK⟩
    exact ⟨K, by rintro _ ⟨x, rfl⟩; exact hK x⟩
  · rintro ⟨K, hK⟩
    refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun x ↦ ?_⟩
    exact (hK (Set.mem_range_self x)).trans (le_max_left K 1)

/-- For an exponentially bounded function $f$ and $K \ge 0$, the supremum exponential distance from
$f$ to $\bot$ is at most $K$ if and only if $\exp(f(x)) \le K$ for all $x \in X$. -/
theorem idempotentSupExpDist_bot_le_iff {X : Type*} {f : X → WithBot ℝ} {K : ℝ}
    (hf : IsIdempotentBounded f) (hK : 0 ≤ K) :
    idempotentSupExpDist f (fun _ ↦ ⊥) ≤ K ↔ ∀ x : X, expWithBot (f x) ≤ K := by
  constructor
  · intro hle x
    have hbot : IsIdempotentBounded (fun _ : X ↦ (⊥ : WithBot ℝ)) :=
      ⟨1, zero_lt_one, fun _ ↦ by simp⟩
    have hx := (idempotentExpDist_le_idempotentSupExpDist hf hbot x).trans hle
    simpa [idempotentExpDist_bot] using hx
  · intro hforall
    refine idempotentSupExpDist_le hK fun x ↦ ?_
    simpa [idempotentExpDist_bot] using hforall x

/-- Characterization of `IsIdempotentBounded` via finiteness (`BddAbove`, guarding totalized real
`sSup`) together with a positive upper bound on `idempotentSupExpDist f (fun _ ↦ ⊥)` (for the
non-redundant equivalence, see `isIdempotentBounded_iff_bddAbove_expDist_bot`). -/
theorem isIdempotentBounded_iff_supExpDist_bot {X : Type*} {f : X → WithBot ℝ} :
    IsIdempotentBounded f ↔
      BddAbove (Set.range fun x ↦ idempotentExpDist (f x) ⊥) ∧
        ∃ K : ℝ, 0 < K ∧ idempotentSupExpDist f (fun _ ↦ ⊥) ≤ K := by
  constructor
  · intro hf
    refine ⟨isIdempotentBounded_iff_bddAbove_expDist_bot.mp hf, ?_⟩
    obtain ⟨K, hK, hle⟩ := hf
    exact ⟨K, hK, (idempotentSupExpDist_bot_le_iff ⟨K, hK, hle⟩ hK.le).mpr hle⟩
  · intro ⟨hbdd, _⟩
    exact isIdempotentBounded_iff_bddAbove_expDist_bot.mpr hbdd

/-- The constant $\bot$ function is exponentially bounded. -/
lemma isIdempotentBounded_bot {X : Type*} :
    IsIdempotentBounded (fun _ : X ↦ (⊥ : WithBot ℝ)) :=
  ⟨1, zero_lt_one, fun _ ↦ by simp⟩

/-- Every constant function $X \to \mathbb{R}_{\max}$ is exponentially bounded. -/
lemma isIdempotentBounded_const {X : Type*} (a : WithBot ℝ) :
    IsIdempotentBounded (fun _ : X ↦ a) :=
  isIdempotentBounded_iff_bddAbove.mpr ⟨a, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Exponentially bounded functions are closed under pointwise binary suprema ($\oplus$). -/
theorem IsIdempotentBounded.sup {X : Type*} {f g : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (hg : IsIdempotentBounded g) :
    IsIdempotentBounded (fun x ↦ f x ⊔ g x) := by
  obtain ⟨K₁, hK₁, hfK⟩ := hf
  obtain ⟨K₂, -, hgK⟩ := hg
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left K₁ K₂), fun x ↦ ?_⟩
  dsimp only
  rw [show f x ⊔ g x = max (f x) (g x) from rfl, expWithBot_max]
  exact max_le_max (hfK x) (hgK x)

/-- Exponentially bounded functions are closed under max-plus scalar addition
$x \mapsto a + f(x)$ for any $a \in \mathbb{R}_{\max}$. -/
theorem IsIdempotentBounded.const_add {X : Type*} {f : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (a : WithBot ℝ) :
    IsIdempotentBounded (fun x ↦ a + f x) := by
  obtain ⟨K, hK, hfK⟩ := hf
  refine ⟨(expWithBot a + 1) * K, mul_pos (by linarith [expWithBot_nonneg a]) hK, fun x ↦ ?_⟩
  rw [expWithBot_add]
  calc
    expWithBot a * expWithBot (f x)
      ≤ expWithBot a * K := mul_le_mul_of_nonneg_left (hfK x) (expWithBot_nonneg a)
    _ ≤ (expWithBot a + 1) * K := mul_le_mul_of_nonneg_right (by linarith) hK.le

/-- Exponentially bounded functions are closed under pointwise max-plus multiplication ($+$). -/
theorem IsIdempotentBounded.add {X : Type*} {f g : X → WithBot ℝ}
    (hf : IsIdempotentBounded f) (hg : IsIdempotentBounded g) :
    IsIdempotentBounded (fun x ↦ f x + g x) := by
  rw [isIdempotentBounded_iff_bddAbove] at hf hg ⊢
  exact bddAbove_range_add hf hg

/-- On a compact space, every continuous real-valued function coerced to `WithBot ℝ` is
exponentially bounded. -/
theorem isIdempotentBounded_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : IsIdempotentBounded (fun x ↦ (f x : WithBot ℝ)) := by
  rw [isIdempotentBounded_iff_bddAbove]
  refine ⟨(‖f‖ : WithBot ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact WithBot.coe_le_coe.mpr (ContinuousMap.apply_le_norm f x)

/-- On a compact space, every upper semicontinuous function into `WithBot ℝ` is exponentially
bounded. -/
theorem isIdempotentBounded_of_upperSemicontinuous {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → WithBot ℝ} (hf : UpperSemicontinuous f) :
    IsIdempotentBounded f :=
  isIdempotentBounded_iff_bddAbove.mpr (bddAbove_range_withBot_of_upperSemicontinuous hf)

end IdempotentBounded

/-! ### Section 2: Upper Semicontinuous Envelope $\lambda^{\mathrm{usc}}$ -/

section UscEnvelope

/-- The upper semicontinuous envelope $\lambda^{\mathrm{usc}}(x) = \inf\{\varphi(x) \mid
\varphi \in C(X, \mathbb{R}),\; \lambda \le \varphi\}$ of a function
$\lambda : X \to \mathbb{R}_{\max}$, defined as the infimum over the image of continuous
majorants so that non-majorants never contribute totalized empty-infimum values. -/
noncomputable def uscEnvelope {X : Type*} [TopologicalSpace X]
    (lam : X → WithBot ℝ) (x : X) : WithBot ℝ :=
  sInf ((fun φ : C(X, ℝ) ↦ (φ x : WithBot ℝ)) ''
    {φ : C(X, ℝ) | ∀ y : X, lam y ≤ (φ y : WithBot ℝ)})

/-- Definitional unfolding of `PaperLib.MeasureTheory.uscEnvelope`. -/
lemma uscEnvelope_def {X : Type*} [TopologicalSpace X] (lam : X → WithBot ℝ) (x : X) :
    uscEnvelope lam x = sInf ((fun φ : C(X, ℝ) ↦ (φ x : WithBot ℝ)) ''
      {φ : C(X, ℝ) | ∀ y : X, lam y ≤ (φ y : WithBot ℝ)}) := by rfl

private lemma uscEnvelope_set_nonempty {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (x : X) :
    ((fun φ : C(X, ℝ) ↦ (φ x : WithBot ℝ)) ''
      {φ : C(X, ℝ) | ∀ y : X, lam y ≤ (φ y : WithBot ℝ)}).Nonempty := by
  obtain ⟨M, hM⟩ := bddAbove_exists_coe hlam
  exact ⟨(M : WithBot ℝ), ContinuousMap.const X M, fun y ↦ by simpa using hM y, rfl⟩

/-- Every bounded-above function $\lambda : X \to \mathbb{R}_{\max}$ is dominated pointwise by its
upper semicontinuous envelope $\lambda^{\mathrm{usc}}$. -/
theorem le_uscEnvelope {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (x : X) :
    lam x ≤ uscEnvelope lam x := by
  rw [uscEnvelope_def]
  refine le_csInf (uscEnvelope_set_nonempty hlam x) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact hφ x

/-- Any continuous majorant $\varphi \in C(X, \mathbb{R})$ of $\lambda$ also majorizes
`uscEnvelope lam`. -/
theorem uscEnvelope_le_of_le {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (φ : C(X, ℝ)) (hφ : ∀ y : X, lam y ≤ (φ y : WithBot ℝ)) (x : X) :
    uscEnvelope lam x ≤ (φ x : WithBot ℝ) := by
  rw [uscEnvelope_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨φ, hφ, rfl⟩

/-- Any uniform upper bound $b \in \mathbb{R}_{\max}$ for $\lambda$ is also a uniform upper bound
for `uscEnvelope lam`. -/
theorem uscEnvelope_le_of_forall_le {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    {b : WithBot ℝ} (hb : ∀ y : X, lam y ≤ b) (x : X) :
    uscEnvelope lam x ≤ b := by
  cases b with
  | bot =>
    refine withBot_le_of_forall_lt_coe fun c _ ↦ ?_
    exact uscEnvelope_le_of_le (ContinuousMap.const X c)
      (fun y ↦ (hb y).trans bot_le) x
  | coe M =>
    exact uscEnvelope_le_of_le (ContinuousMap.const X M) (fun y ↦ by simpa using hb y) x

/-- The upper semicontinuous envelope preserves boundedness above in `WithBot ℝ`. -/
theorem bddAbove_range_uscEnvelope {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) :
    BddAbove (Set.range (uscEnvelope lam)) := by
  obtain ⟨b, hb⟩ := hlam
  refine ⟨b, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact uscEnvelope_le_of_forall_le (fun y ↦ hb (Set.mem_range_self y)) x

/-- The upper semicontinuous envelope preserves `IsIdempotentBounded`. -/
theorem isIdempotentBounded_uscEnvelope {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : IsIdempotentBounded lam) :
    IsIdempotentBounded (uscEnvelope lam) := by
  rw [isIdempotentBounded_iff_bddAbove] at hlam ⊢
  exact bddAbove_range_uscEnvelope hlam

/-- For any bounded-above function $\lambda : X \to \mathbb{R}_{\max}$, its envelope
`uscEnvelope lam` is upper semicontinuous. -/
theorem upperSemicontinuous_uscEnvelope {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) :
    UpperSemicontinuous (uscEnvelope lam) := by
  intro x₀ c hc
  rw [uscEnvelope_def, csInf_lt_iff (OrderBot.bddBelow _) (uscEnvelope_set_nonempty hlam x₀)] at hc
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hφc⟩ := hc
  cases c with
  | bot => exact (not_lt_bot hφc).elim
  | coe r =>
    rw [WithBot.coe_lt_coe] at hφc
    filter_upwards [φ.continuous.continuousAt.eventually (Iio_mem_nhds hφc)] with x hx
    exact (uscEnvelope_le_of_le φ hφ x).trans_lt (WithBot.coe_lt_coe.mpr hx)

/-- If $\lambda : X \to \mathbb{R}_{\max}$ is bounded above with nonempty idempotent support, then
`uscEnvelope lam` is a Maslov density. -/
theorem isMaslovDensity_uscEnvelope {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hne : (idempotentSupport lam).Nonempty) :
    IsMaslovDensity (uscEnvelope lam) := by
  rw [isMaslovDensity_iff]
  refine ⟨upperSemicontinuous_uscEnvelope hlam, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, ?_⟩
  rw [mem_idempotentSupport] at hx₀ ⊢
  intro hbot
  have hle : lam x₀ ≤ ⊥ := hbot ▸ le_uscEnvelope hlam x₀
  exact hx₀ (le_bot_iff.mp hle)

/-- Monotonicity of `uscEnvelope` on bounded-above functions. -/
theorem uscEnvelope_mono {X : Type*} [TopologicalSpace X] {lam₁ lam₂ : X → WithBot ℝ}
    (hle : lam₁ ≤ lam₂) (hlam₂ : BddAbove (Set.range lam₂)) :
    uscEnvelope lam₁ ≤ uscEnvelope lam₂ := by
  intro x
  rw [uscEnvelope_def, uscEnvelope_def]
  refine csInf_le_csInf (OrderBot.bddBelow _) (uscEnvelope_set_nonempty hlam₂ x) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ, fun y ↦ (hle y).trans (hφ y), rfl⟩

/-- Idempotence of the upper semicontinuous envelope on bounded-above functions:
$(\lambda^{\mathrm{usc}})^{\mathrm{usc}} = \lambda^{\mathrm{usc}}$. -/
theorem uscEnvelope_idem {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) :
    uscEnvelope (uscEnvelope lam) = uscEnvelope lam := by
  ext x
  refine le_antisymm ?_ (le_uscEnvelope (bddAbove_range_uscEnvelope hlam) x)
  rw [uscEnvelope_def (lam := lam)]
  refine le_csInf (uscEnvelope_set_nonempty hlam x) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact uscEnvelope_le_of_le φ (fun y ↦ uscEnvelope_le_of_le φ hφ y) x

/-- On a pseudometric (in particular metric) space, every bounded-above upper semicontinuous
function $\lambda : X \to \mathbb{R}_{\max}$ coincides with its upper semicontinuous envelope
`uscEnvelope lam`. -/
theorem uscEnvelope_eq_self {X : Type*} [PseudoMetricSpace X] {lam : X → WithBot ℝ}
    (hlam : UpperSemicontinuous lam) (hbdd : BddAbove (Set.range lam)) :
    uscEnvelope lam = lam := by
  obtain ⟨M, hM⟩ := bddAbove_exists_coe hbdd
  ext x₀
  refine le_antisymm ?_ (le_uscEnvelope hbdd x₀)
  refine withBot_le_of_forall_lt_coe fun c hc ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hlam x₀ (c : WithBot ℝ) hc)
  let B : ℝ := max M c + 1
  have hcB : c < B := by dsimp [B]; linarith [le_max_right M c]
  have hMB : M ≤ B := by dsimp [B]; linarith [le_max_left M c]
  let φ : C(X, ℝ) :=
    ⟨fun y ↦ min B (c + ((B - c) / δ) * dist y x₀),
      continuous_const.min
        (continuous_const.add
          (continuous_const.mul (continuous_id.dist continuous_const)))⟩
  have hφ : ∀ y : X, lam y ≤ (φ y : WithBot ℝ) := by
    intro y
    rcases lt_or_ge (dist y x₀) δ with hlt | hge
    · have hly : lam y < (c : WithBot ℝ) := hball (by simpa [Metric.mem_ball, dist_comm] using hlt)
      have hcφ : c ≤ φ y := by
        change c ≤ min B (c + ((B - c) / δ) * dist y x₀)
        refine le_min hcB.le ?_
        have hterm : 0 ≤ ((B - c) / δ) * dist y x₀ :=
          mul_nonneg (div_nonneg (by linarith) hδ.le) dist_nonneg
        linarith
      exact hly.le.trans (WithBot.coe_le_coe.mpr hcφ)
    · have hslope : B ≤ c + ((B - c) / δ) * dist y x₀ := by
        have hmul : ((B - c) / δ) * δ ≤ ((B - c) / δ) * dist y x₀ :=
          mul_le_mul_of_nonneg_left hge (div_nonneg (by linarith) hδ.le)
        have hcancel : ((B - c) / δ) * δ = B - c := div_mul_cancel₀ _ hδ.ne'
        linarith
      have hφB : φ y = B := min_eq_left hslope
      rw [hφB]
      exact (hM y).trans (WithBot.coe_le_coe.mpr hMB)
  have hφx₀ : φ x₀ = c := by
    change min B (c + ((B - c) / δ) * dist x₀ x₀) = c
    rw [dist_self, mul_zero, add_zero, min_eq_right hcB.le]
  calc
    uscEnvelope lam x₀ ≤ (φ x₀ : WithBot ℝ) := uscEnvelope_le_of_le φ hφ x₀
    _ = (c : WithBot ℝ) := by rw [hφx₀]

/-- Least upper semicontinuous majorant property on pseudometric spaces: if $\lambda \le u$ with
$u$ upper semicontinuous and bounded above, then $\lambda^{\mathrm{usc}} \le u$. -/
theorem uscEnvelope_le_of_upperSemicontinuous {X : Type*} [PseudoMetricSpace X]
    {lam u : X → WithBot ℝ} (hle : lam ≤ u) (hu : UpperSemicontinuous u)
    (hbdd : BddAbove (Set.range u)) :
    uscEnvelope lam ≤ u := by
  simpa [uscEnvelope_eq_self hu hbdd] using uscEnvelope_mono hle hbdd

end UscEnvelope

/-! ### Section 3: Envelope Characterization of Equality of Induced Functionals -/

section FunctionalEnvelope

variable {X : Type*}

/-- On a compact space, a bounded-above function $\lambda : X \to \mathbb{R}_{\max}$ is majorized
by $\varphi \in C(X, \mathbb{R})$ if and only if $m_\lambda(-\varphi) \le 0$. -/
theorem le_coe_iff_idempotentFunctional_neg_le_zero [TopologicalSpace X] [CompactSpace X]
    {lam : X → WithBot ℝ} (hlam : BddAbove (Set.range lam)) (φ : C(X, ℝ)) :
    (∀ x : X, lam x ≤ (φ x : WithBot ℝ)) ↔ idempotentFunctional lam (-φ) ≤ 0 := by
  have hpt : ∀ x : X, lam x ≤ (φ x : WithBot ℝ) ↔ lam x + ((-φ x : ℝ) : WithBot ℝ) ≤ 0 := by
    intro x
    cases lam x with
    | bot => simp
    | coe r =>
      rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe, WithBot.coe_le_coe]
      constructor <;> intro h <;> linarith
  constructor
  · intro h
    rw [idempotentFunctional_def]
    refine csSup_le' ?_
    rintro _ ⟨x, rfl⟩
    exact (hpt x).mp (h x)
  · intro h x
    have hle : lam x + ((-φ x : ℝ) : WithBot ℝ) ≤ idempotentFunctional lam (-φ) := by
      rw [idempotentFunctional_def]
      exact le_csSup (bddAbove_range_add_continuous hlam (-φ)) (Set.mem_range_self x)
    exact (hpt x).mpr (hle.trans h)

/-- On a compact space, passing from a bounded-above function $\lambda$ to its upper semicontinuous
envelope $\lambda^{\mathrm{usc}}$ leaves the induced idempotent functional on $C(X, \mathbb{R})$
unchanged. -/
theorem idempotentFunctional_uscEnvelope [TopologicalSpace X] [CompactSpace X]
    {lam : X → WithBot ℝ} (hlam : BddAbove (Set.range lam)) (h : C(X, ℝ)) :
    idempotentFunctional (uscEnvelope lam) h = idempotentFunctional lam h := by
  refine le_antisymm ?_ ?_
  · cases hv : idempotentFunctional lam h with
    | bot =>
      have hlam_bot : ∀ y : X, lam y ≤ ⊥ := by
        intro y
        have hy : lam y + (h y : WithBot ℝ) ≤ ⊥ := by
          rw [← hv, idempotentFunctional_def]
          exact le_csSup (bddAbove_range_add_continuous hlam h) (Set.mem_range_self y)
        rcases WithBot.add_eq_bot.mp (le_bot_iff.mp hy) with hly | hhy
        · exact hly.le
        · exact absurd hhy WithBot.coe_ne_bot
      rw [idempotentFunctional_def]
      refine csSup_le' ?_
      rintro _ ⟨x, rfl⟩
      have hx : uscEnvelope lam x = ⊥ := le_bot_iff.mp (uscEnvelope_le_of_forall_le hlam_bot x)
      simp [hx]
    | coe c =>
      let φ : C(X, ℝ) := continuousConstAdd c (-h)
      have hφ : ∀ y : X, lam y ≤ (φ y : WithBot ℝ) := by
        intro y
        have hy : lam y + (h y : WithBot ℝ) ≤ (c : WithBot ℝ) := by
          rw [← hv, idempotentFunctional_def]
          exact le_csSup (bddAbove_range_add_continuous hlam h) (Set.mem_range_self y)
        cases hly : lam y with
        | bot => exact bot_le
        | coe r =>
          rw [hly, ← WithBot.coe_add, WithBot.coe_le_coe] at hy
          rw [WithBot.coe_le_coe]
          dsimp only [φ]
          rw [continuousConstAdd_apply, ContinuousMap.neg_apply]
          linarith
      rw [idempotentFunctional_def]
      refine csSup_le' ?_
      rintro _ ⟨x, rfl⟩
      have hx : uscEnvelope lam x ≤ (φ x : WithBot ℝ) := uscEnvelope_le_of_le φ hφ x
      have hsum : (φ x : WithBot ℝ) + (h x : WithBot ℝ) = (c : WithBot ℝ) := by
        rw [← WithBot.coe_add]
        congr 1
        dsimp only [φ]
        rw [continuousConstAdd_apply, ContinuousMap.neg_apply]
        ring
      exact (add_le_add_left hx (h x : WithBot ℝ)).trans_eq hsum
  · rw [idempotentFunctional_def, idempotentFunctional_def]
    refine csSup_le' ?_
    rintro _ ⟨x, rfl⟩
    have hx : lam x + (h x : WithBot ℝ) ≤ uscEnvelope lam x + (h x : WithBot ℝ) :=
      add_le_add_left (le_uscEnvelope hlam x) (h x : WithBot ℝ)
    exact hx.trans
      (le_csSup (bddAbove_range_add_continuous (bddAbove_range_uscEnvelope hlam) h)
        (Set.mem_range_self x))

/-- On a compact space, pointwise comparison of upper semicontinuous envelopes is equivalent to
pointwise comparison of induced idempotent functionals on $C(X, \mathbb{R})$. -/
theorem uscEnvelope_le_iff_idempotentFunctional_le [TopologicalSpace X] [CompactSpace X]
    {lam₁ lam₂ : X → WithBot ℝ}
    (h₁ : BddAbove (Set.range lam₁)) (h₂ : BddAbove (Set.range lam₂)) :
    uscEnvelope lam₁ ≤ uscEnvelope lam₂ ↔
      ∀ h : C(X, ℝ), idempotentFunctional lam₁ h ≤ idempotentFunctional lam₂ h := by
  constructor
  · intro hle h
    rw [← idempotentFunctional_uscEnvelope h₁ h, ← idempotentFunctional_uscEnvelope h₂ h,
      idempotentFunctional_def, idempotentFunctional_def]
    refine csSup_le' ?_
    rintro _ ⟨x, rfl⟩
    exact (add_le_add_left (hle x) (h x : WithBot ℝ)).trans
      (le_csSup (bddAbove_range_add_continuous (bddAbove_range_uscEnvelope h₂) h)
        (Set.mem_range_self x))
  · intro hle x
    rw [uscEnvelope_def, uscEnvelope_def]
    refine csInf_le_csInf (OrderBot.bddBelow _) (uscEnvelope_set_nonempty h₂ x) ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨φ, ?_, rfl⟩
    change ∀ y : X, lam₁ y ≤ (φ y : WithBot ℝ)
    rw [le_coe_iff_idempotentFunctional_neg_le_zero h₁]
    exact (hle (-φ)).trans ((le_coe_iff_idempotentFunctional_neg_le_zero h₂ φ).mp hφ)

/-- On a compact space, two bounded-above functions $\lambda_1, \lambda_2 : X \to \mathbb{R}_{\max}$
have the same upper semicontinuous envelope if and only if they induce the same idempotent
functional on $C(X, \mathbb{R})$. -/
theorem uscEnvelope_eq_iff_idempotentFunctional_eq [TopologicalSpace X] [CompactSpace X]
    {lam₁ lam₂ : X → WithBot ℝ}
    (h₁ : BddAbove (Set.range lam₁)) (h₂ : BddAbove (Set.range lam₂)) :
    uscEnvelope lam₁ = uscEnvelope lam₂ ↔
      ∀ h : C(X, ℝ), idempotentFunctional lam₁ h = idempotentFunctional lam₂ h := by
  constructor
  · intro heq h
    rw [← idempotentFunctional_uscEnvelope h₁ h, heq, idempotentFunctional_uscEnvelope h₂ h]
  · intro heq
    exact le_antisymm
      ((uscEnvelope_le_iff_idempotentFunctional_le h₁ h₂).mpr fun h ↦ (heq h).le)
      ((uscEnvelope_le_iff_idempotentFunctional_le h₂ h₁).mpr fun h ↦ (heq h).ge)

/-- Maximality of upper semicontinuous densities on a compact pseudometric space: if $\lambda$ is
upper semicontinuous and $\lambda_1$ is bounded above with the same induced functional on
$C(X, \mathbb{R})$, then $\lambda_1 \le \lambda$. -/
theorem le_of_idempotentFunctional_eq_of_upperSemicontinuous
    [PseudoMetricSpace X] [CompactSpace X] {lam lam₁ : X → WithBot ℝ}
    (hlam : UpperSemicontinuous lam) (hlam₁ : BddAbove (Set.range lam₁))
    (heq : ∀ h : C(X, ℝ), idempotentFunctional lam₁ h = idempotentFunctional lam h) :
    lam₁ ≤ lam := by
  have hbdd : BddAbove (Set.range lam) := bddAbove_range_withBot_of_upperSemicontinuous hlam
  have henv : uscEnvelope lam₁ = uscEnvelope lam :=
    (uscEnvelope_eq_iff_idempotentFunctional_eq hlam₁ hbdd).mpr heq
  intro x
  calc
    lam₁ x ≤ uscEnvelope lam₁ x := le_uscEnvelope hlam₁ x
    _ = uscEnvelope lam x := congrFun henv x
    _ = lam x := congrFun (uscEnvelope_eq_self hlam hbdd) x

/-- Uniqueness of upper semicontinuous densities on a compact pseudometric space: two upper
semicontinuous functions inducing the same functional on $C(X, \mathbb{R})$ are equal. -/
theorem eq_of_idempotentFunctional_eq_of_upperSemicontinuous
    [PseudoMetricSpace X] [CompactSpace X] {lam₁ lam₂ : X → WithBot ℝ}
    (h₁ : UpperSemicontinuous lam₁) (h₂ : UpperSemicontinuous lam₂)
    (heq : ∀ h : C(X, ℝ), idempotentFunctional lam₁ h = idempotentFunctional lam₂ h) :
    lam₁ = lam₂ :=
  le_antisymm
    (le_of_idempotentFunctional_eq_of_upperSemicontinuous h₂
      (bddAbove_range_withBot_of_upperSemicontinuous h₁) heq)
    (le_of_idempotentFunctional_eq_of_upperSemicontinuous h₁
      (bddAbove_range_withBot_of_upperSemicontinuous h₂) fun h ↦ (heq h).symm)

end FunctionalEnvelope

/-! ### Section 4: Maximal Extension / Idempotent Integral $\hat{m}_\lambda$ -/

section IdempotentIntegral

/-- The idempotent (Maslov) integral $\hat{m}_\lambda(h) = \bigoplus_{x \in X}
(\lambda(x) \odot h(x)) = \sup_{x \in X} (\lambda(x) + h(x))$ of an arbitrary function
$h : X \to \mathbb{R}_{\max}$ against a density $\lambda : X \to \mathbb{R}_{\max}$. -/
noncomputable def idempotentIntegral {X : Type*} (lam h : X → WithBot ℝ) : WithBot ℝ :=
  ⨆ x : X, lam x + h x

/-- Definitional unfolding of `PaperLib.MeasureTheory.idempotentIntegral`. -/
lemma idempotentIntegral_def {X : Type*} (lam h : X → WithBot ℝ) :
    idempotentIntegral lam h = ⨆ x : X, lam x + h x := by rfl

/-- On continuous real-valued functions coerced to `WithBot ℝ`, `idempotentIntegral` agrees with
`idempotentFunctional`. -/
@[simp]
lemma idempotentIntegral_coe_continuous {X : Type*} [TopologicalSpace X]
    (lam : X → WithBot ℝ) (h : C(X, ℝ)) :
    idempotentIntegral lam (fun x ↦ (h x : WithBot ℝ)) = idempotentFunctional lam h := by
  rw [idempotentIntegral_def, idempotentFunctional_def]
  rfl

@[simp]
lemma idempotentIntegral_bot_right {X : Type*} (lam : X → WithBot ℝ) :
    idempotentIntegral lam (fun _ ↦ ⊥) = ⊥ :=
  le_antisymm (csSup_le' <| by rintro _ ⟨x, rfl⟩; simp) bot_le

@[simp]
lemma idempotentIntegral_bot_left {X : Type*} (h : X → WithBot ℝ) :
    idempotentIntegral (fun _ ↦ ⊥) h = ⊥ :=
  le_antisymm (csSup_le' <| by rintro _ ⟨x, rfl⟩; simp) bot_le

@[simp]
lemma idempotentIntegral_zero_right {X : Type*} (lam : X → WithBot ℝ) :
    idempotentIntegral lam (fun _ ↦ 0) = sSup (Set.range lam) := by
  simp [idempotentIntegral_def, iSup]

/-- Every pointwise term $\lambda(x) + h(x)$ is bounded above by `idempotentIntegral lam h` when
both $\lambda$ and $h$ are bounded above. -/
lemma le_idempotentIntegral {X : Type*} {lam h : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hh : BddAbove (Set.range h)) (x : X) :
    lam x + h x ≤ idempotentIntegral lam h :=
  le_csSup (bddAbove_range_add hlam hh) (Set.mem_range_self x)

/-- Upper bound criterion for `idempotentIntegral`. -/
lemma idempotentIntegral_le {X : Type*} {lam h : X → WithBot ℝ} {b : WithBot ℝ}
    (hb : ∀ x : X, lam x + h x ≤ b) :
    idempotentIntegral lam h ≤ b :=
  csSup_le' <| by rintro _ ⟨x, rfl⟩; exact hb x

private lemma idempotentIntegral_coe_add_le {X : Type*} {lam h : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hh : BddAbove (Set.range h)) (r : ℝ) :
    idempotentIntegral lam (fun x ↦ (r : WithBot ℝ) + h x) ≤
      (r : WithBot ℝ) + idempotentIntegral lam h := by
  refine idempotentIntegral_le fun x ↦ ?_
  have heq : lam x + ((r : WithBot ℝ) + h x) = (r : WithBot ℝ) + (lam x + h x) := by
    rw [add_left_comm]
  rw [heq]
  exact add_le_add_right (le_idempotentIntegral hlam hh x) (r : WithBot ℝ)

/-- Max-plus homogeneity of `idempotentIntegral` for all scalars $a \in \mathbb{R}_{\max}$
(including $a = \bot$). -/
theorem idempotentIntegral_const_add {X : Type*} {lam h : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hh : BddAbove (Set.range h)) (a : WithBot ℝ) :
    idempotentIntegral lam (fun x ↦ a + h x) = a + idempotentIntegral lam h := by
  cases a with
  | bot => simp
  | coe r =>
    refine le_antisymm (idempotentIntegral_coe_add_le hlam hh r) ?_
    have hh' : BddAbove (Set.range fun x ↦ (r : WithBot ℝ) + h x) :=
      bddAbove_range_add ⟨(r : WithBot ℝ), by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hh
    have hneg := idempotentIntegral_coe_add_le hlam hh' (-r)
    have hcancel : (fun x ↦ ((-r : ℝ) : WithBot ℝ) + ((r : WithBot ℝ) + h x)) = h := by
      ext x
      rw [← add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, zero_add]
    rw [hcancel] at hneg
    calc
      (r : WithBot ℝ) + idempotentIntegral lam h
        ≤ (r : WithBot ℝ) + (((-r : ℝ) : WithBot ℝ) +
            idempotentIntegral lam (fun x ↦ (r : WithBot ℝ) + h x)) :=
          add_le_add_right hneg (r : WithBot ℝ)
      _ = idempotentIntegral lam (fun x ↦ (r : WithBot ℝ) + h x) := by
          rw [← add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, zero_add]

/-- Max-plus additivity of `idempotentIntegral` over pointwise binary suprema of bounded-above
functions. -/
theorem idempotentIntegral_sup {X : Type*} {lam h₁ h₂ : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hh₁ : BddAbove (Set.range h₁))
    (hh₂ : BddAbove (Set.range h₂)) :
    idempotentIntegral lam (fun x ↦ h₁ x ⊔ h₂ x) =
      idempotentIntegral lam h₁ ⊔ idempotentIntegral lam h₂ := by
  have hsup : BddAbove (Set.range fun x ↦ h₁ x ⊔ h₂ x) :=
    isIdempotentBounded_iff_bddAbove.mp
      ((isIdempotentBounded_iff_bddAbove.mpr hh₁).sup (isIdempotentBounded_iff_bddAbove.mpr hh₂))
  refine le_antisymm (idempotentIntegral_le fun x ↦ ?_) (sup_le ?_ ?_)
  · rcases le_total (h₁ x) (h₂ x) with h | h
    · rw [sup_eq_right.mpr h]
      exact (le_idempotentIntegral hlam hh₂ x).trans le_sup_right
    · rw [sup_eq_left.mpr h]
      exact (le_idempotentIntegral hlam hh₁ x).trans le_sup_left
  · refine idempotentIntegral_le fun x ↦ ?_
    exact (add_le_add_right le_sup_left (lam x)).trans (le_idempotentIntegral hlam hsup x)
  · refine idempotentIntegral_le fun x ↦ ?_
    exact (add_le_add_right le_sup_right (lam x)).trans (le_idempotentIntegral hlam hsup x)

/-- Monotonicity of `idempotentIntegral` in the integrand. -/
theorem idempotentIntegral_mono_right {X : Type*} {lam h₁ h₂ : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (hh₂ : BddAbove (Set.range h₂)) (hle : h₁ ≤ h₂) :
    idempotentIntegral lam h₁ ≤ idempotentIntegral lam h₂ :=
  idempotentIntegral_le fun x ↦
    (add_le_add_right (hle x) (lam x)).trans (le_idempotentIntegral hlam hh₂ x)

/-- Monotonicity of `idempotentIntegral` in the density. -/
theorem idempotentIntegral_mono_left {X : Type*} {lam₁ lam₂ h : X → WithBot ℝ}
    (hlam₂ : BddAbove (Set.range lam₂)) (hh : BddAbove (Set.range h)) (hle : lam₁ ≤ lam₂) :
    idempotentIntegral lam₁ h ≤ idempotentIntegral lam₂ h :=
  idempotentIntegral_le fun x ↦
    (add_le_add_left (hle x) (h x)).trans (le_idempotentIntegral hlam₂ hh x)

/-- Maximality of the idempotent integral associated to an upper semicontinuous density on a
compact pseudometric space: any bounded-above density inducing the same functional on
$C(X, \mathbb{R})$ produces a smaller or equal idempotent integral on every bounded-above
function. -/
theorem idempotentIntegral_le_of_idempotentFunctional_eq
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {lam lam₁ h : X → WithBot ℝ}
    (hlam : UpperSemicontinuous lam) (hlam₁ : BddAbove (Set.range lam₁))
    (hh : BddAbove (Set.range h))
    (heq : ∀ f : C(X, ℝ), idempotentFunctional lam₁ f = idempotentFunctional lam f) :
    idempotentIntegral lam₁ h ≤ idempotentIntegral lam h :=
  idempotentIntegral_mono_left (bddAbove_range_withBot_of_upperSemicontinuous hlam) hh
    (le_of_idempotentFunctional_eq_of_upperSemicontinuous hlam hlam₁ heq)

end IdempotentIntegral

/-! ### Section 5: Max-Plus Indicators, Set Idempotent Measures, and Regularity -/

section IndicatorAndSetMeasure

/-- The max-plus indicator function $\chi_A : X \to \mathbb{R}_{\max}$ of a subset $A \subseteq X$,
taking value $0$ on $A$ and $\bot = -\infty$ outside $A$. -/
noncomputable def idempotentIndicator {X : Type*} (A : Set X) (x : X) : WithBot ℝ := by
  classical exact if x ∈ A then 0 else ⊥

/-- Definitional unfolding of `PaperLib.MeasureTheory.idempotentIndicator` for decidable
membership. -/
lemma idempotentIndicator_def {X : Type*} (A : Set X) (x : X) [Decidable (x ∈ A)] :
    idempotentIndicator A x = if x ∈ A then 0 else ⊥ := by
  unfold idempotentIndicator
  split_ifs <;> rfl

/-- Evaluating `idempotentIndicator A` at a point $x \in A$ yields $0$. -/
@[simp, grind =]
lemma idempotentIndicator_of_mem {X : Type*} {A : Set X} {x : X} (hx : x ∈ A) :
    idempotentIndicator A x = 0 := by
  classical simp [idempotentIndicator_def, hx]

/-- Evaluating `idempotentIndicator A` at a point $x \notin A$ yields $\bot = -\infty$. -/
@[simp, grind =]
lemma idempotentIndicator_of_notMem {X : Type*} {A : Set X} {x : X} (hx : x ∉ A) :
    idempotentIndicator A x = ⊥ := by
  classical simp [idempotentIndicator_def, hx]

/-- The max-plus indicator of the empty set is identically $\bot$. -/
@[simp]
lemma idempotentIndicator_empty {X : Type*} :
    idempotentIndicator (∅ : Set X) = fun _ ↦ ⊥ := by
  ext x
  exact idempotentIndicator_of_notMem (Set.notMem_empty x)

/-- The max-plus indicator of `Set.univ` is identically $0$. -/
@[simp]
lemma idempotentIndicator_univ {X : Type*} :
    idempotentIndicator (Set.univ : Set X) = fun _ ↦ 0 := by
  ext x
  exact idempotentIndicator_of_mem (Set.mem_univ x)

/-- Every max-plus indicator is bounded above by $0$. -/
lemma idempotentIndicator_le_zero {X : Type*} (A : Set X) (x : X) :
    idempotentIndicator A x ≤ 0 := by
  classical
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

/-- Max-plus indicator of a union equals the pointwise supremum of indicators. -/
@[simp]
lemma idempotentIndicator_union {X : Type*} (A B : Set X) (x : X) :
    idempotentIndicator (A ∪ B) x = idempotentIndicator A x ⊔ idempotentIndicator B x := by
  classical
  by_cases hA : x ∈ A
  · simp [hA, idempotentIndicator_le_zero]
  · by_cases hB : x ∈ B
    · simp [hA, hB]
    · simp [hA, hB]

/-- The range of `idempotentIndicator A` is bounded above by $0$. -/
lemma bddAbove_range_idempotentIndicator {X : Type*} (A : Set X) :
    BddAbove (Set.range (idempotentIndicator A)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact idempotentIndicator_le_zero A x⟩

/-- Every max-plus indicator `idempotentIndicator A` is exponentially bounded. -/
lemma isIdempotentBounded_idempotentIndicator {X : Type*} (A : Set X) :
    IsIdempotentBounded (idempotentIndicator A) :=
  isIdempotentBounded_iff_bddAbove.mpr (bddAbove_range_idempotentIndicator A)

/-- The max-plus indicator of a closed subset is upper semicontinuous. -/
theorem upperSemicontinuous_idempotentIndicator_of_isClosed {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClosed A) :
    UpperSemicontinuous (idempotentIndicator A) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  rcases lt_or_ge (0 : WithBot ℝ) c with hc | hc
  · convert isOpen_univ
    ext x
    exact ⟨fun _ ↦ Set.mem_univ x,
      fun _ ↦ (idempotentIndicator_le_zero A x).trans_lt hc⟩
  · rcases eq_bot_or_bot_lt c with rfl | hbot
    · convert isOpen_empty
      ext x
      simp
    · convert hA.isOpen_compl
      ext x
      classical
      by_cases hx : x ∈ A
      · simp [hx, not_lt.mpr hc]
      · simp [hx, hbot]

/-- On a pseudometric space, the upper semicontinuous envelope of the max-plus indicator of $A$
is the max-plus indicator of the closure $\overline{A}$. -/
theorem uscEnvelope_idempotentIndicator {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    uscEnvelope (idempotentIndicator A) = idempotentIndicator (closure A) := by
  refine le_antisymm ?_ ?_
  · refine uscEnvelope_le_of_upperSemicontinuous (fun x ↦ ?_)
      (upperSemicontinuous_idempotentIndicator_of_isClosed isClosed_closure)
      (bddAbove_range_idempotentIndicator (closure A))
    classical
    by_cases hx : x ∈ A
    · simp [hx, subset_closure hx]
    · simp [hx]
  · intro x
    classical
    by_cases hx : x ∈ closure A
    · rw [idempotentIndicator_of_mem hx, uscEnvelope_def]
      refine le_csInf (uscEnvelope_set_nonempty (bddAbove_range_idempotentIndicator A) x) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      have hsub : A ⊆ {y : X | (0 : ℝ) ≤ φ y} := fun y hy ↦ by
        have hle := hφ y
        rw [idempotentIndicator_of_mem hy, ← WithBot.coe_zero, WithBot.coe_le_coe] at hle
        exact hle
      have hcl : closure A ⊆ {y : X | (0 : ℝ) ≤ φ y} :=
        closure_minimal hsub (isClosed_le continuous_const φ.continuous)
      exact WithBot.coe_le_coe.mpr (hcl hx)
    · rw [idempotentIndicator_of_notMem hx]
      exact bot_le

/-- The set-valued idempotent measure $m_\lambda(A) = \hat{m}_\lambda(\chi_A)$ induced by a
density $\lambda : X \to \mathbb{R}_{\max}$. -/
noncomputable def setIdempotentMeasure {X : Type*} (lam : X → WithBot ℝ) (A : Set X) :
    WithBot ℝ :=
  idempotentIntegral lam (idempotentIndicator A)

/-- Definitional unfolding of `PaperLib.MeasureTheory.setIdempotentMeasure`. -/
lemma setIdempotentMeasure_def {X : Type*} (lam : X → WithBot ℝ) (A : Set X) :
    setIdempotentMeasure lam A = idempotentIntegral lam (idempotentIndicator A) := by rfl

/-- For a bounded-above density $\lambda$, the set idempotent measure $m_\lambda(A)$ equals
$\sup_{x \in A} \lambda(x) = \mathrm{sSup}(\lambda '' A)$. -/
theorem setIdempotentMeasure_eq_sSup_image {X : Type*} {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (A : Set X) :
    setIdempotentMeasure lam A = sSup (lam '' A) := by
  refine le_antisymm ?_ ?_
  · rw [setIdempotentMeasure_def]
    refine idempotentIntegral_le fun x ↦ ?_
    classical
    by_cases hx : x ∈ A
    · rw [idempotentIndicator_of_mem hx, add_zero]
      exact le_csSup (hlam.mono (Set.image_subset_range lam A)) ⟨x, hx, rfl⟩
    · simp [idempotentIndicator_of_notMem hx]
  · refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [setIdempotentMeasure_def]
    have hEq : lam x = lam x + idempotentIndicator A x := by
      rw [idempotentIndicator_of_mem hx, add_zero]
    rw [hEq]
    exact le_idempotentIntegral hlam (bddAbove_range_idempotentIndicator A) x

/-- The set idempotent measure of the empty set is $\bot = -\infty$. -/
@[simp]
lemma setIdempotentMeasure_empty {X : Type*} (lam : X → WithBot ℝ) :
    setIdempotentMeasure lam ∅ = ⊥ := by
  rw [setIdempotentMeasure_def, idempotentIndicator_empty, idempotentIntegral_bot_right]

/-- The set idempotent measure of a singleton $\{x\}$ equals $\lambda(x)$. -/
@[simp]
theorem setIdempotentMeasure_singleton {X : Type*} (lam : X → WithBot ℝ) (x : X) :
    setIdempotentMeasure lam {x} = lam x := by
  rw [setIdempotentMeasure_def]
  have hle : ∀ y : X, lam y + idempotentIndicator {x} y ≤ lam x := by
    intro y
    classical
    by_cases hy : y = x
    · subst hy; simp
    · simp [idempotentIndicator_of_notMem (show y ∉ ({x} : Set X) from hy)]
  refine le_antisymm (idempotentIntegral_le hle) ?_
  have hbdd : BddAbove (Set.range fun y : X ↦ lam y + idempotentIndicator {x} y) :=
    ⟨lam x, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  rw [idempotentIntegral_def]
  simpa [iSup] using le_csSup hbdd (Set.mem_range_self x)

/-- The set idempotent measure of the whole space equals $\sup_{x \in X} \lambda(x)$. -/
lemma setIdempotentMeasure_univ {X : Type*} (lam : X → WithBot ℝ) :
    setIdempotentMeasure lam Set.univ = sSup (Set.range lam) := by
  rw [setIdempotentMeasure_def, idempotentIndicator_univ, idempotentIntegral_zero_right]

/-- Finite max-plus additivity of `setIdempotentMeasure`:
$m_\lambda(A \cup B) = m_\lambda(A) \oplus m_\lambda(B)$. -/
theorem setIdempotentMeasure_union {X : Type*} {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (A B : Set X) :
    setIdempotentMeasure lam (A ∪ B) =
      setIdempotentMeasure lam A ⊔ setIdempotentMeasure lam B := by
  rw [setIdempotentMeasure_def, setIdempotentMeasure_def, setIdempotentMeasure_def]
  have hind : idempotentIndicator (A ∪ B) =
      fun x ↦ idempotentIndicator A x ⊔ idempotentIndicator B x := by
    ext x; exact idempotentIndicator_union A B x
  rw [hind]
  exact idempotentIntegral_sup hlam (bddAbove_range_idempotentIndicator A)
    (bddAbove_range_idempotentIndicator B)

/-- Monotonicity of `setIdempotentMeasure` with respect to set inclusion. -/
theorem setIdempotentMeasure_mono {X : Type*} {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) {A B : Set X} (hAB : A ⊆ B) :
    setIdempotentMeasure lam A ≤ setIdempotentMeasure lam B := by
  rw [setIdempotentMeasure_def, setIdempotentMeasure_def]
  refine idempotentIntegral_mono_right hlam (bddAbove_range_idempotentIndicator B) fun x ↦ ?_
  classical
  by_cases hx : x ∈ A
  · simp [hx, hAB hx]
  · simp [hx]

/-- Complete max-plus additivity of `setIdempotentMeasure` over arbitrary unions:
$m_\lambda(\bigcup_j A_j) = \bigoplus_j m_\lambda(A_j)$. -/
theorem setIdempotentMeasure_iUnion {X ι : Type*} {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (A : ι → Set X) :
    setIdempotentMeasure lam (⋃ j, A j) = ⨆ j, setIdempotentMeasure lam (A j) := by
  have hbdd_j : BddAbove (Set.range fun j ↦ setIdempotentMeasure lam (A j)) := by
    have ⟨b, hb⟩ := hlam
    refine ⟨b, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [setIdempotentMeasure_eq_sSup_image hlam]
    refine csSup_le' ?_
    rintro _ ⟨x, -, rfl⟩
    exact hb (Set.mem_range_self x)
  refine le_antisymm ?_ ?_
  · rw [setIdempotentMeasure_eq_sSup_image hlam]
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_iUnion] at hx
    obtain ⟨j, hxj⟩ := hx
    have hlj : lam x ≤ setIdempotentMeasure lam (A j) := by
      rw [setIdempotentMeasure_eq_sSup_image hlam]
      exact le_csSup (hlam.mono (Set.image_subset_range lam (A j))) ⟨x, hxj, rfl⟩
    exact hlj.trans (le_ciSup hbdd_j j)
  · refine csSup_le' ?_
    rintro _ ⟨j, rfl⟩
    exact setIdempotentMeasure_mono hlam (Set.subset_iUnion A j)

/-- Maximality of the set idempotent measure induced by an upper semicontinuous density on a
compact pseudometric space. -/
theorem setIdempotentMeasure_le_of_idempotentFunctional_eq
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {lam lam₁ : X → WithBot ℝ}
    (hlam : UpperSemicontinuous lam) (hlam₁ : BddAbove (Set.range lam₁))
    (heq : ∀ f : C(X, ℝ), idempotentFunctional lam₁ f = idempotentFunctional lam f) (A : Set X) :
    setIdempotentMeasure lam₁ A ≤ setIdempotentMeasure lam A :=
  idempotentIntegral_le_of_idempotentFunctional_eq hlam hlam₁
    (bddAbove_range_idempotentIndicator A) heq

/-- Inner regularity of `setIdempotentMeasure` with respect to compact subsets on any topological
space: $m_\lambda(A) = \sup\{m_\lambda(K) \mid K \subseteq A,\; K\text{ compact}\}$. -/
theorem setIdempotentMeasure_inner_regular {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : BddAbove (Set.range lam)) (A : Set X) :
    setIdempotentMeasure lam A =
      sSup {v | ∃ K ⊆ A, IsCompact K ∧ v = setIdempotentMeasure lam K} := by
  have hle : ∀ v ∈ {v | ∃ K ⊆ A, IsCompact K ∧ v = setIdempotentMeasure lam K},
      v ≤ setIdempotentMeasure lam A := by
    rintro _ ⟨K, hKA, -, rfl⟩
    exact setIdempotentMeasure_mono hlam hKA
  have hbdd : BddAbove {v | ∃ K ⊆ A, IsCompact K ∧ v = setIdempotentMeasure lam K} :=
    ⟨setIdempotentMeasure lam A, hle⟩
  refine le_antisymm ?_ (csSup_le' hle)
  rw [setIdempotentMeasure_eq_sSup_image hlam]
  refine csSup_le' ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_csSup hbdd ?_
  exact ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton,
    (setIdempotentMeasure_singleton lam x).symm⟩

/-- Outer regularity of `setIdempotentMeasure` with respect to open supersets for a bounded-above
upper semicontinuous density on any topological space:
$m_\lambda(A) = \inf\{m_\lambda(U) \mid U\text{ open},\; A \subseteq U\}$. -/
theorem setIdempotentMeasure_outer_regular {X : Type*} [TopologicalSpace X] {lam : X → WithBot ℝ}
    (hlam : UpperSemicontinuous lam) (hbdd : BddAbove (Set.range lam)) (A : Set X) :
    setIdempotentMeasure lam A =
      sInf {v | ∃ U, IsOpen U ∧ A ⊆ U ∧ v = setIdempotentMeasure lam U} := by
  set S : Set (WithBot ℝ) := {v | ∃ U, IsOpen U ∧ A ⊆ U ∧ v = setIdempotentMeasure lam U}
  have hSne : S.Nonempty := ⟨setIdempotentMeasure lam Set.univ, Set.univ, isOpen_univ,
    Set.subset_univ A, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro _ ⟨U, -, hAU, rfl⟩
    exact setIdempotentMeasure_mono hbdd hAU
  · refine withBot_le_of_forall_lt_coe fun c hc ↦ ?_
    let U : Set X := lam ⁻¹' Set.Iio (c : WithBot ℝ)
    have hUopen : IsOpen U := (upperSemicontinuous_iff_isOpen_preimage.mp hlam) (c : WithBot ℝ)
    have hAU : A ⊆ U := fun x hx ↦ by
      have hle : lam x ≤ setIdempotentMeasure lam A := by
        rw [setIdempotentMeasure_eq_sSup_image hbdd]
        exact le_csSup (hbdd.mono (Set.image_subset_range lam A)) ⟨x, hx, rfl⟩
      exact hle.trans_lt hc
    have hUc : setIdempotentMeasure lam U ≤ (c : WithBot ℝ) := by
      rw [setIdempotentMeasure_eq_sSup_image hbdd]
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      exact le_of_lt hx
    exact (csInf_le (OrderBot.bddBelow S) ⟨U, hUopen, hAU, rfl⟩).trans hUc

/-- Continuity from above along decreasing sequences of compact sets in a Hausdorff space for a
bounded-above upper semicontinuous density:
$m_\lambda\bigl(\bigcap_{n} K_n\bigr) = \inf_{n} m_\lambda(K_n)$. -/
theorem setIdempotentMeasure_iInter_of_antitone_isCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] {lam : X → WithBot ℝ} (hlam : UpperSemicontinuous lam)
    (hbdd : BddAbove (Set.range lam)) {K : ℕ → Set X}
    (hanti : Antitone K) (hcomp : ∀ n : ℕ, IsCompact (K n)) :
    setIdempotentMeasure lam (⋂ n, K n) = ⨅ n, setIdempotentMeasure lam (K n) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    exact setIdempotentMeasure_mono hbdd (Set.iInter_subset K n)
  · refine withBot_le_of_forall_lt_coe fun c hc ↦ ?_
    let F : ℕ → Set X := fun n ↦ K n ∩ {x : X | (c : WithBot ℝ) ≤ lam x}
    have hclosed_super : IsClosed {x : X | (c : WithBot ℝ) ≤ lam x} := by
      have hcompl : {x : X | (c : WithBot ℝ) ≤ lam x}ᶜ = lam ⁻¹' Set.Iio (c : WithBot ℝ) := by
        ext x; simp [not_le]
      rw [← isOpen_compl_iff, hcompl]
      exact (upperSemicontinuous_iff_isOpen_preimage.mp hlam) (c : WithBot ℝ)
    have hF_empty : ∃ N : ℕ, F N = ∅ := by
      by_contra hne
      push Not at hne
      have hFd : ∀ n : ℕ, F (n + 1) ⊆ F n := fun n ↦
        Set.inter_subset_inter_left _ (hanti (Nat.le_succ n))
      have hF0 : IsCompact (F 0) := (hcomp 0).inter_right hclosed_super
      have hFcl : ∀ n : ℕ, IsClosed (F n) := fun n ↦ (hcomp n).isClosed.inter hclosed_super
      obtain ⟨x, hx⟩ :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hFd hne hF0 hFcl
      rw [Set.mem_iInter] at hx
      have hxK : x ∈ ⋂ n, K n := Set.mem_iInter.mpr fun n ↦ (hx n).1
      have hxc : (c : WithBot ℝ) ≤ lam x := (hx 0).2
      have hle : lam x ≤ setIdempotentMeasure lam (⋂ n, K n) := by
        rw [setIdempotentMeasure_eq_sSup_image hbdd]
        exact le_csSup (hbdd.mono (Set.image_subset_range lam (⋂ n, K n))) ⟨x, hxK, rfl⟩
      exact not_lt_of_ge (hxc.trans hle) hc
    obtain ⟨N, hFN⟩ := hF_empty
    have hKN : setIdempotentMeasure lam (K N) ≤ (c : WithBot ℝ) := by
      rw [setIdempotentMeasure_eq_sSup_image hbdd]
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      by_contra hgt
      have hxF : x ∈ F N := ⟨hx, le_of_not_ge hgt⟩
      rw [hFN] at hxF
      exact Set.notMem_empty x hxF
    exact (ciInf_le (OrderBot.bddBelow _) N).trans hKN

/-- Non-degeneracy witness: on $\mathbb{R}$, the upper semicontinuous envelope of the max-plus
indicator of the open interval $(0, 1)$ attains $0$ at $0$ even though $\chi_{(0, 1)}(0) = \bot$. -/
theorem uscEnvelope_idempotentIndicator_Ioo_zero :
    idempotentIndicator (Set.Ioo (0 : ℝ) 1) 0 = ⊥ ∧
      uscEnvelope (idempotentIndicator (Set.Ioo (0 : ℝ) 1)) 0 = 0 := by
  refine ⟨idempotentIndicator_of_notMem (by simp), ?_⟩
  rw [uscEnvelope_idempotentIndicator, closure_Ioo zero_ne_one]
  exact idempotentIndicator_of_mem (Set.left_mem_Icc.mpr zero_le_one)

end IndicatorAndSetMeasure

end PaperLib.MeasureTheory
