module

public import PaperLib.Computability.InfiniteTime.Separation
public import PaperLib.Computability.InfiniteTime.StatePadding

/-!
# Partial Functions, Welch $\liminf$ Computability, Output-Tape Embeddings, and Semi-Decidability

This module develops reusable partial-function, $\liminf$-computability, finitary
output-tape embedding, Busy Beaver halting-witness attainment, unary induced function, and
ITTM semi-decidability APIs for deterministic $1$-tape (`ITTM1`) and $3$-tape (`ITTM3`)
Infinite-Time Turing Machines over binary tapes $\mathbb{N} \to \mathrm{Bool}$:

- $1$-tape ITTM computed partial functions (`ITTM1.evalPartFun`), evaluation of `zeroCleanerITTM1`
  (`zeroCleanerITTM1_evalPartFun`), state-padding invariance (`ITTM1.evalPartFun_castLE`), and
  finite-step separation corollaries against `allZeroDetectorITTM3`
  (`ITTM1.evalPartFun_ne_allZeroDetector_of_firstHaltsAt_nat`,
  `exists_isITTMComputable_ne_ittm1_evalPartFun_of_firstHaltsAt_nat`).
- Bitwise-negated conjugation (`negTapeDual`) on partial binary-tape functions, $3$-tape Welch
  $\liminf$ computed partial functions (`ITTM3.evalPartFunLimInf`) using raw
  `ITTM3.evalConfigLimInf` trajectories, exact Welch duality
  (`ITTM3.mem_evalPartFunLimInf_toLimInfDual_iff`, `ITTM3.evalPartFunLimInf_toLimInfDual`),
  $\liminf$ computability classes (`IsITTMComputableWithAtMostStatesLimInf`,
  `IsITTMComputableLimInf`), duality equivalences
  (`isITTMComputableWithAtMostStates_iff_limInf_dual`, `isITTMComputable_iff_limInf_dual`), and
  positive/negative witnesses.
- Output-tape embedding `FinitaryTM.toITTM3Output` executing a classical finitary Turing machine
  on `ITTM3Config.outputTape` while keeping `inputTape` and `scratchTape` unchanged and looping in
  `ITTMState.limit` for $\alpha \ge \omega$, preserving both halting and non-halting across all
  ordinals (`FinitaryTM.halts_toITTM3Output_iff`), together with halting-witness attainment lemmas
  for Radó's classical Busy Beaver functions
  (`exists_haltsOnBlank_score_eq_finitaryBusyBeaverSigma`,
  `exists_haltsOnBlank_time_eq_finitaryBusyBeaverShift`,
  `exists_haltsOnBlankWithUnary_unaryScore_eq_unaryFinitaryBusyBeaverSigma`).
- Unary induced partial and totalized functions (`unaryInducedPartFun`, `IsUnaryInducedTotal`,
  `unaryInducedTotal`), $3$-tape ITTM-computable total unary functions (`IsITTMComputableUnary`),
  exact equivalence with `IsITTMComputable` (`isITTMComputableUnary_iff_exists_isITTMComputable`),
  and ITTM semi-decidability predicates on $\mathbb{N}$ (`IsITTMSemiDecidableNat`) and
  $\mathbb{N} \times \mathbb{N}$ via Cantor pairing (`IsITTMSemiDecidableRel`), with countability
  and positive/negative diagonalization witnesses.

## Main declarations

- `ITTM1.evalPartFun`, `ITTM1.evalPartFun_dom_iff`, `ITTM1.evalPartFun_eq_some_of_firstHaltsAt`,
  `ITTM1.mem_evalPartFun_iff`, `zeroCleanerITTM1_evalPartFun`,
  `ITTM1.evalPartFun_ne_allZeroDetector_of_firstHaltsAt_nat`,
  `exists_isITTMComputable_ne_ittm1_evalPartFun_of_firstHaltsAt_nat`: $1$-tape computed partial
  functions and finite-step blank-detector separation.
- `negTapeDual`, `ITTM3.evalPartFunLimInf`, `ITTM3.evalPartFunLimInf_dom_iff`,
  `ITTM3.evalPartFunLimInf_eq_some_of_firstHaltsAtLimInf`, `ITTM3.mem_evalPartFunLimInf_iff`,
  `ITTM3.mem_evalPartFunLimInf_toLimInfDual_iff`, `IsITTMComputableWithAtMostStatesLimInf`,
  `IsITTMComputableLimInf`, `isITTMComputableWithAtMostStates_iff_limInf_dual`,
  `isITTMComputable_iff_limInf_dual`: Welch $\liminf$ partial-function semantics and duality.
- `FinitaryTM.toITTM3Output`, `FinitaryTM.toITTM3Output_injective`,
  `FinitaryTM.evalConfig_toITTM3Output_natCast`,
  `FinitaryTM.firstHaltsAt_toITTM3Output_natCast_iff`, `FinitaryTM.halts_toITTM3Output_iff`,
  `FinitaryTM.unaryTape_mem_evalPartFun_toITTM3Output_of_haltsOnBlankWithUnary`,
  `exists_haltsOnBlank_score_eq_finitaryBusyBeaverSigma`,
  `exists_haltsOnBlank_time_eq_finitaryBusyBeaverShift`,
  `exists_haltsOnBlankWithUnary_unaryScore_eq_unaryFinitaryBusyBeaverSigma`: output-tape finitary
  embedding and halting-witness attainment for classical Busy Beaver maxima.
- `unaryInducedPartFun`, `IsUnaryInducedTotal`, `unaryInducedTotal`, `IsITTMComputableUnary`,
  `isITTMComputableUnary_iff_exists_isITTMComputable`, `IsITTMSemiDecidableNat`,
  `IsITTMSemiDecidableRel`, `isITTMSemiDecidableRel_iff_exists_ittm3`: unary induced partial and
  total functions, ITTM unary computability, and ITTM semi-decidability on $\mathbb{N}$ and
  $\mathbb{N} \times \mathbb{N}$.
-/

@[expose] public section

section OneTapePartialFunction

namespace ITTM1

variable {m n : ℕ}

/-- Partial function $\varphi^{(1)}_M : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup
(\mathbb{N} \to \mathrm{Bool})$ computed by a $1$-tape ITTM $M$, defined at `input` when $M$
halts on `input` and returning the tape at the unique first halting ordinal stage. -/
noncomputable def evalPartFun (M : ITTM1 n) : (ℕ → Bool) →. (ℕ → Bool) := fun input ↦
  { Dom := ∃ α : Ordinal.{0}, M.FirstHaltsAt input α
    get := fun h ↦ (M.evalConfig input (Classical.choose h)).tape }

/-- Definitional equality for `ITTM1.evalPartFun`. -/
lemma evalPartFun_def (M : ITTM1 n) :
    M.evalPartFun = fun input ↦
      { Dom := ∃ α : Ordinal.{0}, M.FirstHaltsAt input α
        get := fun h ↦ (M.evalConfig input (Classical.choose h)).tape } := rfl

/-- Domain characterization of `ITTM1.evalPartFun` in terms of `ITTM1.FirstHaltsAt`. -/
lemma evalPartFun_dom_iff_exists_firstHaltsAt (M : ITTM1 n) (input : ℕ → Bool) :
    (M.evalPartFun input).Dom ↔ ∃ α : Ordinal.{0}, M.FirstHaltsAt input α := Iff.rfl

/-- An input tape belongs to the domain of `M.evalPartFun` iff $M$ halts on `input`. -/
@[simp, grind =] theorem evalPartFun_dom_iff (M : ITTM1 n) (input : ℕ → Bool) :
    (M.evalPartFun input).Dom ↔ M.Halts input :=
  M.exists_firstHaltsAt_iff_halts input

/-- If a $1$-tape ITTM $M$ first halts on `input` at ordinal stage $\alpha$, then `M.evalPartFun`
evaluates on `input` to `Part.some` of the tape at stage $\alpha$. -/
theorem evalPartFun_eq_some_of_firstHaltsAt {M : ITTM1 n} {input : ℕ → Bool} {α : Ordinal.{0}}
    (hα : M.FirstHaltsAt input α) :
    M.evalPartFun input = Part.some (M.evalConfig input α).tape := by
  refine Part.ext' (iff_of_true ⟨α, hα⟩ trivial) fun hdom _ ↦ ?_
  change (M.evalConfig input (Classical.choose hdom)).tape = (M.evalConfig input α).tape
  rw [(Classical.choose_spec hdom).unique hα]

/-- An output tape `out` belongs to `M.evalPartFun input` iff $M$ first halts on `input` at some
ordinal stage $\alpha$ with tape `out`. -/
@[simp, grind =] theorem mem_evalPartFun_iff (M : ITTM1 n) (input out : ℕ → Bool) :
    out ∈ M.evalPartFun input ↔
      ∃ α : Ordinal.{0}, M.FirstHaltsAt input α ∧ (M.evalConfig input α).tape = out := by
  refine ⟨fun ⟨hdom, h⟩ ↦ ⟨Classical.choose hdom, Classical.choose_spec hdom, h⟩, ?_⟩
  rintro ⟨α, hα, rfl⟩
  rw [evalPartFun_eq_some_of_firstHaltsAt hα]
  exact Part.mem_some _

/-- State padding `ITTM1.castLE` preserves `ITTM1.evalPartFun`. -/
@[simp, grind =] theorem evalPartFun_castLE (h : m ≤ n) (M : ITTM1 m) :
    (M.castLE h).evalPartFun = M.evalPartFun := by
  ext input out
  simp only [mem_evalPartFun_iff, firstHaltsAt_castLE_iff, evalConfig_castLE]

/-- No $1$-tape ITTM $M \in \mathcal{M}^{(1)}_C$ that first halts on $\widehat{0}$ at a finite
ordinal stage $k \in \mathbb{N}$ computes the same partial function as `allZeroDetectorITTM3`. -/
theorem evalPartFun_ne_allZeroDetector_of_firstHaltsAt_nat {C : ℕ} (M : ITTM1 C) (k : ℕ)
    (hk : M.FirstHaltsAt (unaryTape 0) (k : Ordinal.{0})) :
    M.evalPartFun ≠ allZeroDetectorITTM3.evalPartFun := by
  intro heq
  obtain ⟨x, hx_ne, hfirst, htape_ne⟩ := M.not_computes_allZeroDetector_in_finite_steps k hk
  have h3 : Part.some (M.evalConfig x (k : Ordinal.{0})).tape = Part.some (unaryTape 0) := by
    rw [← M.evalPartFun_eq_some_of_firstHaltsAt hfirst, heq,
      allZeroDetectorITTM3_evalPartFun_of_ne_blank hx_ne]
  exact htape_ne (Part.some_injective h3)

end ITTM1

/-- On every input tape `input`, `zeroCleanerITTM1.evalPartFun` evaluates to
`Part.some (unaryTape 0)`. -/
@[simp, grind =] theorem zeroCleanerITTM1_evalPartFun (input : ℕ → Bool) :
    zeroCleanerITTM1.evalPartFun input = Part.some (unaryTape 0) := by
  rw [zeroCleanerITTM1.evalPartFun_eq_some_of_firstHaltsAt (zeroCleanerITTM1_firstHaltsAt input),
    zeroCleanerITTM1_evalConfig_omega0_add_one]

/-- For every $1$-tape ITTM $M \in \mathcal{M}^{(1)}_C$ that first halts on $\widehat{0}$ at a
finite ordinal stage $k \in \mathbb{N}$, there exists a $3$-tape ITTM-computable partial function
(witnessed by `allZeroDetectorITTM3.evalPartFun`) distinct from `M.evalPartFun`. -/
theorem exists_isITTMComputable_ne_ittm1_evalPartFun_of_firstHaltsAt_nat {C : ℕ} (M : ITTM1 C)
    (k : ℕ) (hk : M.FirstHaltsAt (unaryTape 0) (k : Ordinal.{0})) :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), IsITTMComputable f ∧ M.evalPartFun ≠ f :=
  ⟨allZeroDetectorITTM3.evalPartFun, isITTMComputable_allZeroDetector,
    M.evalPartFun_ne_allZeroDetector_of_firstHaltsAt_nat k hk⟩

end OneTapePartialFunction

section WelchLimInfComputability

/-- Bitwise-negation conjugate $f^{\neg}(x) := \neg f(\neg x)$ of a partial binary-tape function
$f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup (\mathbb{N} \to \mathrm{Bool})$. -/
def negTapeDual (f : (ℕ → Bool) →. (ℕ → Bool)) : (ℕ → Bool) →. (ℕ → Bool) :=
  fun x ↦ (f (negTape x)).map negTape

/-- Definitional equality for `negTapeDual`. -/
lemma negTapeDual_def (f : (ℕ → Bool) →. (ℕ → Bool)) :
    negTapeDual f = fun x ↦ (f (negTape x)).map negTape := rfl

/-- Evaluation of `negTapeDual f` on an input tape `x`. -/
lemma negTapeDual_apply (f : (ℕ → Bool) →. (ℕ → Bool)) (x : ℕ → Bool) :
    negTapeDual f x = (f (negTape x)).map negTape := rfl

/-- An output tape $y$ belongs to `negTapeDual f x` iff $\neg y \in f(\neg x)$. -/
@[simp, grind =] theorem mem_negTapeDual_iff (f : (ℕ → Bool) →. (ℕ → Bool)) (x y : ℕ → Bool) :
    y ∈ negTapeDual f x ↔ negTape y ∈ f (negTape x) := by
  rw [negTapeDual_apply, Part.mem_map_iff]
  refine ⟨?_, fun h ↦ ⟨negTape y, h, negTape_negTape y⟩⟩
  rintro ⟨z, hz, rfl⟩; rwa [negTape_negTape]

/-- Applying `negTapeDual` twice returns the original partial function. -/
@[simp, grind =] theorem negTapeDual_negTapeDual (f : (ℕ → Bool) →. (ℕ → Bool)) :
    negTapeDual (negTapeDual f) = f := by
  ext x y; simp only [mem_negTapeDual_iff, negTape_negTape]

/-- Bitwise conjugation `negTapeDual` is an involution on `(ℕ → Bool) →. (ℕ → Bool)`. -/
theorem negTapeDual_involutive : Function.Involutive negTapeDual := negTapeDual_negTapeDual

/-- On a lifted total function `PFun.lift g`, `negTapeDual` conjugates input and output by
`negTape`. -/
@[simp] theorem negTapeDual_lift (g : (ℕ → Bool) → (ℕ → Bool)) :
    negTapeDual (PFun.lift g) = PFun.lift (fun x ↦ negTape (g (negTape x))) := by
  ext x y
  simp only [mem_negTapeDual_iff, PFun.coe_val, Part.mem_some_iff]
  exact ⟨fun h ↦ by rw [← h, negTape_negTape], fun h ↦ by rw [h, negTape_negTape]⟩

namespace ITTM3

variable {n : ℕ}

/-- Partial function $\varphi^{\liminf}_M : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup
(\mathbb{N} \to \mathrm{Bool})$ computed by a $3$-tape ITTM $M$ under Welch's $\liminf$ limit
convention, returning `ITTM3Config.outputTape` of `M.evalConfigLimInf` at the unique first halting
ordinal stage whenever $M$ halts under $\liminf$ on its input tape. -/
noncomputable def evalPartFunLimInf (M : ITTM3 n) : (ℕ → Bool) →. (ℕ → Bool) := fun input ↦
  { Dom := ∃ α : Ordinal.{0}, M.FirstHaltsAtLimInf input α
    get := fun h ↦ (M.evalConfigLimInf input (Classical.choose h)).outputTape }

/-- Definitional equality for `ITTM3.evalPartFunLimInf`. -/
lemma evalPartFunLimInf_def (M : ITTM3 n) :
    M.evalPartFunLimInf = fun input ↦
      { Dom := ∃ α : Ordinal.{0}, M.FirstHaltsAtLimInf input α
        get := fun h ↦ (M.evalConfigLimInf input (Classical.choose h)).outputTape } := rfl

/-- Domain characterization of `ITTM3.evalPartFunLimInf` in terms of `ITTM3.FirstHaltsAtLimInf`. -/
lemma evalPartFunLimInf_dom_iff_exists_firstHaltsAtLimInf (M : ITTM3 n) (input : ℕ → Bool) :
    (M.evalPartFunLimInf input).Dom ↔ ∃ α : Ordinal.{0}, M.FirstHaltsAtLimInf input α := Iff.rfl

/-- An input tape belongs to the domain of `M.evalPartFunLimInf` iff $M$ halts under Welch's
$\liminf$ convention on `input`. -/
@[simp, grind =] theorem evalPartFunLimInf_dom_iff (M : ITTM3 n) (input : ℕ → Bool) :
    (M.evalPartFunLimInf input).Dom ↔ M.HaltsLimInf input :=
  M.exists_firstHaltsAtLimInf_iff_haltsLimInf input

/-- If a $3$-tape ITTM $M$ first halts under $\liminf$ on `input` at ordinal stage $\alpha$, then
`M.evalPartFunLimInf` evaluates on `input` to `Part.some` of the output tape at stage $\alpha$. -/
theorem evalPartFunLimInf_eq_some_of_firstHaltsAtLimInf {M : ITTM3 n} {input : ℕ → Bool}
    {α : Ordinal.{0}} (hα : M.FirstHaltsAtLimInf input α) :
    M.evalPartFunLimInf input = Part.some (M.evalConfigLimInf input α).outputTape := by
  refine Part.ext' (iff_of_true ⟨α, hα⟩ trivial) fun hdom _ ↦ ?_
  change (M.evalConfigLimInf input (Classical.choose hdom)).outputTape =
    (M.evalConfigLimInf input α).outputTape
  rw [(Classical.choose_spec hdom).unique hα]

/-- An output tape `out` belongs to `M.evalPartFunLimInf input` iff $M$ first halts under $\liminf$
on `input` at some ordinal stage $\alpha$ with output tape `out`. -/
@[simp, grind =] theorem mem_evalPartFunLimInf_iff (M : ITTM3 n) (input out : ℕ → Bool) :
    out ∈ M.evalPartFunLimInf input ↔
      ∃ α : Ordinal.{0}, M.FirstHaltsAtLimInf input α ∧
        (M.evalConfigLimInf input α).outputTape = out := by
  refine ⟨fun ⟨hdom, h⟩ ↦ ⟨Classical.choose hdom, Classical.choose_spec hdom, h⟩, ?_⟩
  rintro ⟨α, hα, rfl⟩
  rw [evalPartFunLimInf_eq_some_of_firstHaltsAtLimInf hα]
  exact Part.mem_some _

/-- Exact Welch duality bridge between `ITTM3.evalPartFunLimInf` and `ITTM3.evalPartFun`:
$y \in \varphi^{\liminf}_{M^{\mathrm{dual}}}(x) \iff \neg y \in \varphi_M(\neg x)$. -/
theorem mem_evalPartFunLimInf_toLimInfDual_iff (M : ITTM3 n) (x y : ℕ → Bool) :
    y ∈ M.toLimInfDual.evalPartFunLimInf x ↔ negTape y ∈ M.evalPartFun (negTape x) := by
  rw [mem_evalPartFunLimInf_iff, mem_evalPartFun_iff]
  refine exists_congr fun α ↦ and_congr ?_ ?_
  · simpa only [negTape_negTape] using M.firstHaltsAtLimInf_toLimInfDual_iff (negTape x) α
  · have hout : (M.toLimInfDual.evalConfigLimInf x α).outputTape =
        negTape (M.evalConfig (negTape x) α).outputTape := by
      simpa only [negTape_negTape] using M.evalConfigLimInf_toLimInfDual_outputTape (negTape x) α
    rw [hout]
    exact ⟨fun h ↦ by rw [← h, negTape_negTape], fun h ↦ by rw [h, negTape_negTape]⟩

/-- Symmetric Welch duality bridge: $y \in \varphi_{M^{\mathrm{dual}}}(x) \iff
\neg y \in \varphi^{\liminf}_M(\neg x)$. -/
theorem mem_evalPartFun_toLimInfDual_iff (M : ITTM3 n) (x y : ℕ → Bool) :
    y ∈ M.toLimInfDual.evalPartFun x ↔ negTape y ∈ M.evalPartFunLimInf (negTape x) := by
  have h := M.toLimInfDual.mem_evalPartFunLimInf_toLimInfDual_iff (negTape x) (negTape y)
  simp only [toLimInfDual_toLimInfDual, negTape_negTape] at h
  exact h.symm

/-- Functional Welch duality: `M.toLimInfDual.evalPartFunLimInf = negTapeDual M.evalPartFun`. -/
theorem evalPartFunLimInf_toLimInfDual (M : ITTM3 n) :
    M.toLimInfDual.evalPartFunLimInf = negTapeDual M.evalPartFun := by
  ext x y; rw [mem_evalPartFunLimInf_toLimInfDual_iff, mem_negTapeDual_iff]

/-- Symmetric functional Welch duality:
`M.toLimInfDual.evalPartFun = negTapeDual M.evalPartFunLimInf`. -/
theorem evalPartFun_toLimInfDual (M : ITTM3 n) :
    M.toLimInfDual.evalPartFun = negTapeDual M.evalPartFunLimInf := by
  ext x y; rw [mem_evalPartFun_toLimInfDual_iff, mem_negTapeDual_iff]

end ITTM3

/-- Predicate asserting that a partial function $f$ is computable by a $3$-tape ITTM with at most
$n$ working states under Welch's $\liminf$ convention. -/
def IsITTMComputableWithAtMostStatesLimInf (n : ℕ) (f : (ℕ → Bool) →. (ℕ → Bool)) : Prop :=
  ∃ m ≤ n, ∃ M : ITTM3 m, M.evalPartFunLimInf = f

/-- Definitional equality for `IsITTMComputableWithAtMostStatesLimInf`. -/
lemma isITTMComputableWithAtMostStatesLimInf_def (n : ℕ) (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStatesLimInf n f =
      (∃ m ≤ n, ∃ M : ITTM3 m, M.evalPartFunLimInf = f) := rfl

/-- Unfolding equivalence for `IsITTMComputableWithAtMostStatesLimInf` via $m \le n$. -/
lemma isITTMComputableWithAtMostStatesLimInf_iff_exists_le (n : ℕ)
    (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStatesLimInf n f ↔
      ∃ m ≤ n, ∃ M : ITTM3 m, M.evalPartFunLimInf = f := Iff.rfl

/-- Monotonicity of `IsITTMComputableWithAtMostStatesLimInf` in the state bound $m \le n$. -/
theorem IsITTMComputableWithAtMostStatesLimInf.mono {m n : ℕ} {f : (ℕ → Bool) →. (ℕ → Bool)}
    (hmn : m ≤ n) (hf : IsITTMComputableWithAtMostStatesLimInf m f) :
    IsITTMComputableWithAtMostStatesLimInf n f := by
  rcases hf with ⟨k, hkm, M, rfl⟩; exact ⟨k, hkm.trans hmn, M, rfl⟩

/-- Predicate asserting that a partial function $f$ is computable by some $3$-tape ITTM under
Welch's $\liminf$ convention. -/
def IsITTMComputableLimInf (f : (ℕ → Bool) →. (ℕ → Bool)) : Prop :=
  ∃ n : ℕ, ∃ M : ITTM3 n, M.evalPartFunLimInf = f

/-- Definitional equality for `IsITTMComputableLimInf`. -/
lemma isITTMComputableLimInf_def (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableLimInf f = (∃ n : ℕ, ∃ M : ITTM3 n, M.evalPartFunLimInf = f) := rfl

/-- Characterization of `IsITTMComputableLimInf`. -/
@[simp, grind =] lemma isITTMComputableLimInf_iff (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableLimInf f ↔ ∃ n : ℕ, ∃ M : ITTM3 n, M.evalPartFunLimInf = f := Iff.rfl

/-- Every partial function computable under $\liminf$ with at most $n$ working states belongs to
`IsITTMComputableLimInf`. -/
theorem IsITTMComputableWithAtMostStatesLimInf.isITTMComputableLimInf {n : ℕ}
    {f : (ℕ → Bool) →. (ℕ → Bool)} (hf : IsITTMComputableWithAtMostStatesLimInf n f) :
    IsITTMComputableLimInf f := by
  rcases hf with ⟨m, _, M, rfl⟩; exact ⟨m, M, rfl⟩

/-- Exact state-bounded Welch duality: $f$ is $\limsup$-computable with at most $n$ working states
iff `negTapeDual f` is $\liminf$-computable with at most $n$ working states. -/
theorem isITTMComputableWithAtMostStates_iff_limInf_dual (n : ℕ)
    (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStates n f ↔
      IsITTMComputableWithAtMostStatesLimInf n (negTapeDual f) := by
  rw [isITTMComputableWithAtMostStates_iff_exists_le,
    isITTMComputableWithAtMostStatesLimInf_iff_exists_le]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hmn, M, rfl⟩; exact ⟨m, hmn, M.toLimInfDual, M.evalPartFunLimInf_toLimInfDual⟩
  · rintro ⟨m, hmn, M, hM⟩
    exact ⟨m, hmn, M.toLimInfDual, by rw [M.evalPartFun_toLimInfDual, hM, negTapeDual_negTapeDual]⟩

/-- Symmetric state-bounded Welch duality. -/
theorem isITTMComputableWithAtMostStatesLimInf_iff_dual (n : ℕ)
    (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStatesLimInf n f ↔
      IsITTMComputableWithAtMostStates n (negTapeDual f) := by
  rw [isITTMComputableWithAtMostStates_iff_limInf_dual, negTapeDual_negTapeDual]

/-- Exact $n$-state characterization of `IsITTMComputableWithAtMostStatesLimInf` transferred from
state padding via Welch duality. -/
@[simp, grind =] theorem isITTMComputableWithAtMostStatesLimInf_iff (n : ℕ)
    (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStatesLimInf n f ↔ ∃ M : ITTM3 n, M.evalPartFunLimInf = f := by
  rw [isITTMComputableWithAtMostStatesLimInf_iff_dual, isITTMComputableWithAtMostStates_iff]
  refine ⟨?_, fun ⟨M, hM⟩ ↦ ⟨M.toLimInfDual, by rw [M.evalPartFun_toLimInfDual, hM]⟩⟩
  rintro ⟨M, hM⟩
  exact ⟨M.toLimInfDual, by rw [M.evalPartFunLimInf_toLimInfDual, hM, negTapeDual_negTapeDual]⟩

/-- Exact unrestricted Welch duality: $f$ belongs to `IsITTMComputable` ($\limsup$) iff
`negTapeDual f` belongs to `IsITTMComputableLimInf` ($\liminf$). -/
theorem isITTMComputable_iff_limInf_dual (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputable f ↔ IsITTMComputableLimInf (negTapeDual f) := by
  rw [isITTMComputable_iff, isITTMComputableLimInf_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, M, rfl⟩; exact ⟨n, M.toLimInfDual, M.evalPartFunLimInf_toLimInfDual⟩
  · rintro ⟨n, M, hM⟩
    exact ⟨n, M.toLimInfDual, by rw [M.evalPartFun_toLimInfDual, hM, negTapeDual_negTapeDual]⟩

/-- Symmetric unrestricted Welch duality. -/
theorem isITTMComputableLimInf_iff_dual (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableLimInf f ↔ IsITTMComputable (negTapeDual f) := by
  rw [isITTMComputable_iff_limInf_dual, negTapeDual_negTapeDual]

/-- Positive witness for `IsITTMComputableWithAtMostStatesLimInf` at $0$ working states: the
constant all-`true` total function $x \mapsto \neg \widehat{0}$. -/
theorem isITTMComputableWithAtMostStatesLimInf_zero_const_true :
    IsITTMComputableWithAtMostStatesLimInf 0 (PFun.lift (fun _ ↦ negTape (unaryTape 0))) := by
  simpa only [negTapeDual_lift] using
    (isITTMComputableWithAtMostStates_iff_limInf_dual 0
      (PFun.lift (fun _ ↦ unaryTape 0))).mp isITTMComputableWithAtMostStates_zero_const_blank

/-- Positive witness for `IsITTMComputableWithAtMostStatesLimInf` at every state budget $n$. -/
theorem exists_isITTMComputableWithAtMostStatesLimInf (n : ℕ) :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), IsITTMComputableWithAtMostStatesLimInf n f :=
  ⟨PFun.lift (fun _ ↦ negTape (unaryTape 0)),
    isITTMComputableWithAtMostStatesLimInf_zero_const_true.mono (Nat.zero_le n)⟩

/-- The constant all-`true` function $x \mapsto \neg \widehat{0}$ is $\liminf$-computable. -/
theorem isITTMComputableLimInf_const_true :
    IsITTMComputableLimInf (PFun.lift (fun _ ↦ negTape (unaryTape 0))) :=
  isITTMComputableWithAtMostStatesLimInf_zero_const_true.isITTMComputableLimInf

/-- Positive witness for `IsITTMComputableLimInf`. -/
theorem exists_isITTMComputableLimInf :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), IsITTMComputableLimInf f :=
  ⟨PFun.lift (fun _ ↦ negTape (unaryTape 0)), isITTMComputableLimInf_const_true⟩

/-- Negative witness for `IsITTMComputableLimInf` via Welch duality and Cantor diagonalization. -/
theorem exists_not_isITTMComputableLimInf :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), ¬ IsITTMComputableLimInf f := by
  obtain ⟨f, hf⟩ := exists_not_isITTMComputable
  exact ⟨negTapeDual f, fun h ↦ hf ((isITTMComputable_iff_limInf_dual f).mpr h)⟩

/-- Negative witness for `IsITTMComputableWithAtMostStatesLimInf` at every state budget $n$. -/
theorem exists_not_isITTMComputableWithAtMostStatesLimInf (n : ℕ) :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), ¬ IsITTMComputableWithAtMostStatesLimInf n f := by
  obtain ⟨f, hf⟩ := exists_not_isITTMComputableLimInf
  exact ⟨f, fun h ↦ hf h.isITTMComputableLimInf⟩

end WelchLimInfComputability

section OutputTapeFinitaryEmbedding

namespace FinitaryTM

variable {n : ℕ}

/-- Output-tape embedding of a classical $n$-work-state finitary Turing machine $M$ into `ITTM3 n`:
working transitions execute $M$ on `ITTM3Config.outputTape` while leaving `inputTape` and
`scratchTape` unchanged, and `ITTMActiveState.limit` loops back to `ITTMState.limit` so that
non-halting finitary machines never accidentally halt at or after ordinal stage $\omega$. -/
def toITTM3Output (M : FinitaryTM n) : ITTM3 n where
  initState := M.initState.toITTMState
  trans q b₁ b₂ b₃ :=
    match q with
    | .limit => (.limit, (b₁, b₂, b₃), .stay)
    | .work i =>
      let res := M.trans i b₃
      (res.1.toITTMState, (b₁, b₂, res.2.1), res.2.2)

/-- Definitional equality for `FinitaryTM.toITTM3Output`. -/
lemma toITTM3Output_def (M : FinitaryTM n) :
    M.toITTM3Output =
      { initState := M.initState.toITTMState
        trans := fun q b₁ b₂ b₃ ↦
          match q with
          | .limit => (.limit, (b₁, b₂, b₃), .stay)
          | .work i =>
            let res := M.trans i b₃
            (res.1.toITTMState, (b₁, b₂, res.2.1), res.2.2) } := rfl

/-- The initial control state of `M.toITTM3Output` is `M.initState.toITTMState`. -/
@[simp, grind =] lemma toITTM3Output_initState (M : FinitaryTM n) :
    M.toITTM3Output.initState = M.initState.toITTMState := rfl

/-- On `ITTMActiveState.limit`, `M.toITTM3Output` loops in `ITTMState.limit`. -/
@[simp, grind =] lemma toITTM3Output_trans_limit (M : FinitaryTM n) (b₁ b₂ b₃ : Bool) :
    M.toITTM3Output.trans .limit b₁ b₂ b₃ = (.limit, (b₁, b₂, b₃), .stay) := rfl

/-- On working state `ITTMActiveState.work i`, `M.toITTM3Output` executes `M.trans i b₃` on the
output tape while echoing the scanned input and scratch bits. -/
@[simp, grind =] lemma toITTM3Output_trans_work (M : FinitaryTM n) (i : Fin n)
    (b₁ b₂ b₃ : Bool) :
    M.toITTM3Output.trans (.work i) b₁ b₂ b₃ =
      ((M.trans i b₃).1.toITTMState, (b₁, b₂, (M.trans i b₃).2.1), (M.trans i b₃).2.2) := rfl

/-- The output-tape finitary machine embedding `FinitaryTM.toITTM3Output` is injective. -/
theorem toITTM3Output_injective (n : ℕ) : Function.Injective (@FinitaryTM.toITTM3Output n) := by
  intro M₁ M₂ hM
  ext : 1
  · exact FinitaryTMState.toITTMState_injective n (congrArg ITTM3.initState hM)
  · funext i b
    have ht : M₁.toITTM3Output.trans (.work i) false false b =
        M₂.toITTM3Output.trans (.work i) false false b :=
      congrFun (congrFun (congrFun (congrFun (congrArg ITTM3.trans hM) (.work i)) false) false) b
    simp only [toITTM3Output_trans_work, Prod.mk.injEq] at ht
    exact Prod.ext (FinitaryTMState.toITTMState_injective n ht.1) (Prod.ext ht.2.1.2.2 ht.2.2)

/-- Two classical finitary machines have equal images under `FinitaryTM.toITTM3Output` iff equal. -/
@[simp, grind =] lemma toITTM3Output_inj {M₁ M₂ : FinitaryTM n} :
    M₁.toITTM3Output = M₂.toITTM3Output ↔ M₁ = M₂ :=
  (toITTM3Output_injective n).eq_iff

/-- Single-step commutation between `FinitaryTM.step` and `ITTM3.step` along
`FinitaryTM.toITTM3Output` on the output tape, fixing arbitrary input and scratch tapes. -/
@[simp, grind =] theorem step_toITTM3Output (M : FinitaryTM n) (inT scrT : ℕ → Bool)
    (c : OneTapeTMConfig (FinitaryTMState n)) :
    M.toITTM3Output.step ⟨c.state.toITTMState, c.head, inT, scrT, c.tape⟩ =
      ⟨(M.step c).state.toITTMState, (M.step c).head, inT, scrT, (M.step c).tape⟩ := by
  rcases c with ⟨_ | i, h, T⟩
  · rfl
  · rw [FinitaryTMState.toITTMState_work, ITTM3.step_work, toITTM3Output_trans_work, M.step_work]
    exact ITTM3Config.ext rfl rfl (Function.update_eq_self h inT) (Function.update_eq_self h scrT)
      rfl

/-- Finite-stage trajectory agreement between `M` and `M.toITTM3Output` from arbitrary initial
tapes `(inT, scrT, outT)`: `M` runs on `outT` while `inT` and `scrT` stay fixed. -/
@[simp, grind =] theorem evalConfigTapes_toITTM3Output_natCast (M : FinitaryTM n)
    (inT scrT outT : ℕ → Bool) (k : ℕ) :
    M.toITTM3Output.evalConfigTapes inT scrT outT (k : Ordinal.{0}) =
      ⟨(M.evalSteps k outT).state.toITTMState, (M.evalSteps k outT).head,
        inT, scrT, (M.evalSteps k outT).tape⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ITTM3.evalConfigTapes_add_one, ih, evalSteps_succ,
      M.step_toITTM3Output]

/-- Standard finite-stage trajectory agreement for `FinitaryTM.toITTM3Output`: at every finite
ordinal stage $k \in \mathbb{N}$, `M.toITTM3Output` on `input` simulates `M` on the blank tape
`unaryTape 0` on `outputTape` while leaving `input` and `scratchTape` unchanged. -/
@[simp, grind =] theorem evalConfig_toITTM3Output_natCast (M : FinitaryTM n) (input : ℕ → Bool)
    (k : ℕ) :
    M.toITTM3Output.evalConfig input (k : Ordinal.{0}) =
      ⟨(M.evalSteps k (unaryTape 0)).state.toITTMState, (M.evalSteps k (unaryTape 0)).head,
        input, unaryTape 0, (M.evalSteps k (unaryTape 0)).tape⟩ := by
  rw [ITTM3.evalConfig_def, M.evalConfigTapes_toITTM3Output_natCast]

private lemma evalConfigTapes_toITTM3Output_state_omega0_add (M : FinitaryTM n)
    (inT scrT outT : ℕ → Bool) (β : Ordinal.{0}) :
    (M.toITTM3Output.evalConfigTapes inT scrT outT (Ordinal.omega0 + β)).state = .limit := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, M.toITTM3Output.evalConfigTapes_state_of_isSuccLimit inT scrT outT
      Ordinal.isSuccLimit_omega0]
  | add_one β ih =>
    rw [← add_assoc, ITTM3.evalConfigTapes_add_one]
    rcases hc : M.toITTM3Output.evalConfigTapes inT scrT outT (Ordinal.omega0 + β) with
      ⟨q, h, T₁, T₂, T₃⟩
    rw [hc] at ih; dsimp only at ih; subst ih
    rw [ITTM3.step_limit, toITTM3Output_trans_limit]
  | limit lam hlam _ =>
    exact M.toITTM3Output.evalConfigTapes_state_of_isSuccLimit inT scrT outT
      (Ordinal.isSuccLimit_add Ordinal.omega0 hlam)

/-- At every transfinite ordinal stage $\alpha \ge \omega$, `M.toITTM3Output` remains permanently in
`ITTMState.limit`. -/
theorem evalConfig_toITTM3Output_state_of_omega0_le (M : FinitaryTM n) (input : ℕ → Bool)
    {α : Ordinal.{0}} (hα : Ordinal.omega0 ≤ α) :
    (M.toITTM3Output.evalConfig input α).state = .limit := by
  rw [← Ordinal.add_sub_cancel_of_le hα, ITTM3.evalConfig_def]
  exact M.evalConfigTapes_toITTM3Output_state_omega0_add input (unaryTape 0) (unaryTape 0) _

/-- `M.toITTM3Output` first halts on `input` at finite ordinal stage $k \in \mathbb{N}$ iff $M$
halts on the blank tape at step $k$ and not at any earlier step $j < k$. -/
theorem firstHaltsAt_toITTM3Output_natCast_iff (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) :
    M.toITTM3Output.FirstHaltsAt input (k : Ordinal.{0}) ↔
      M.HaltsInStepsOnBlank k ∧ ∀ j < k, ¬ M.HaltsInStepsOnBlank j := by
  simp only [ITTM3.firstHaltsAt_iff, evalConfig_toITTM3Output_natCast,
    FinitaryTMState.toITTMState_eq_halt_iff, haltsInStepsOnBlank_iff]
  refine and_congr_right' ⟨fun h j hjk ↦ ?_, fun h β hβ ↦ ?_⟩
  · simpa using h (j : Ordinal.{0}) (Nat.cast_lt.mpr hjk)
  · obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 k))
    simpa using h j (Nat.cast_lt.mp hβ)

/-- Exact halting equivalence across all ordinals: `M.toITTM3Output` halts on `input` iff $M$ halts
on the blank tape $\widehat{0}$ in finitely many steps. -/
theorem halts_toITTM3Output_iff (M : FinitaryTM n) (input : ℕ → Bool) :
    M.toITTM3Output.Halts input ↔ M.HaltsOnBlank := by
  simp only [ITTM3.halts_iff, haltsOnBlank_iff, haltsInStepsOnBlank_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(k : Ordinal.{0}), by simpa using hk⟩⟩
  rintro ⟨α, hα⟩
  have hlt : α < Ordinal.omega0 := by
    by_contra! hge
    rw [M.evalConfig_toITTM3Output_state_of_omega0_le input hge] at hα; nomatch hα
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
  exact ⟨k, by simpa using hα⟩

/-- If $M$ halts on blank input, then `M.toITTM3Output` first halts on every input tape `input` at
the finite ordinal stage `M.time`. -/
theorem firstHaltsAt_toITTM3Output_of_haltsOnBlank {M : FinitaryTM n} (h : M.HaltsOnBlank)
    (input : ℕ → Bool) :
    M.toITTM3Output.FirstHaltsAt input (M.time : Ordinal.{0}) := by
  rw [M.firstHaltsAt_toITTM3Output_natCast_iff]
  exact ⟨M.haltsInStepsOnBlank_time h, fun j hj hhalt ↦
    not_le_of_gt hj (M.time_le_of_haltsInStepsOnBlank hhalt)⟩

/-- If $M$ halts on blank input with unary output, then `M.toITTM3Output` outputs
`unaryTape M.unaryScore` on every input tape `input`. -/
theorem unaryTape_mem_evalPartFun_toITTM3Output {M : FinitaryTM n}
    (hu : M.HaltsOnBlankWithUnary) (input : ℕ → Bool) :
    unaryTape M.unaryScore ∈ M.toITTM3Output.evalPartFun input := by
  rcases hu with ⟨k, j, hk, htape⟩
  rw [M.toITTM3Output.evalPartFun_eq_some_of_firstHaltsAt
    (M.firstHaltsAt_toITTM3Output_of_haltsOnBlank ⟨k, hk⟩ input), Part.mem_some_iff,
    M.evalConfig_toITTM3Output_natCast input M.time]
  dsimp only
  rw [← M.evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank hk, htape,
    M.unaryScore_eq_of_haltsInStepsOnBlank_unaryTape hk htape]

/-- On the blank input tape $\widehat{0}$, if $M$ halts on blank input with unary output, then
`unaryTape M.unaryScore ∈ M.toITTM3Output.evalPartFun (unaryTape 0)`. -/
theorem unaryTape_mem_evalPartFun_toITTM3Output_of_haltsOnBlankWithUnary {M : FinitaryTM n}
    (hu : M.HaltsOnBlankWithUnary) :
    unaryTape M.unaryScore ∈ M.toITTM3Output.evalPartFun (unaryTape 0) :=
  M.unaryTape_mem_evalPartFun_toITTM3Output hu (unaryTape 0)

/-- If $M$ does not halt on blank input, then `M.toITTM3Output.evalPartFun input = Part.none`. -/
theorem evalPartFun_toITTM3Output_eq_none_of_not_haltsOnBlank {M : FinitaryTM n}
    (h : ¬ M.HaltsOnBlank) (input : ℕ → Bool) :
    M.toITTM3Output.evalPartFun input = Part.none := by
  rw [Part.eq_none_iff']
  exact fun hdom ↦ h ((M.halts_toITTM3Output_iff input).mp
    ((M.toITTM3Output.exists_firstHaltsAt_iff_halts input).mp hdom))

end FinitaryTM

private lemma finitaryHaltTM_haltsOnBlankWithUnary (n : ℕ) :
    (finitaryHaltTM n).HaltsOnBlankWithUnary :=
  ⟨0, 0,
    ((finitaryHaltTM n).haltsInStepsOnBlank_iff_haltsInSteps 0).mpr
      (finitaryHaltTM_haltsInSteps_zero n (unaryTape 0)),
    congrArg OneTapeTMConfig.tape (finitaryHaltTM_evalSteps n 0 (unaryTape 0))⟩

/-- For every $n \in \mathbb{N}$, the classical Busy Beaver ones-count maximum $\Sigma(n)$ is
attained by an $n$-work-state finitary machine that actually halts on blank input. -/
theorem exists_haltsOnBlank_score_eq_finitaryBusyBeaverSigma (n : ℕ) :
    ∃ M : FinitaryTM n, M.HaltsOnBlank ∧ M.score = finitaryBusyBeaverSigma n := by
  obtain ⟨M, hM⟩ := exists_score_eq_finitaryBusyBeaverSigma n
  by_cases hhalt : M.HaltsOnBlank
  · exact ⟨M, hhalt, hM⟩
  · exact ⟨finitaryHaltTM n, (finitaryHaltTM_haltsOnBlankWithUnary n).haltsOnBlank, by
      rw [finitaryHaltTM_score, ← hM, M.score_of_not_haltsOnBlank hhalt]⟩

/-- For every $n \in \mathbb{N}$, the classical Busy Beaver shift maximum $S(n)$ is attained by an
$n$-work-state finitary machine that actually halts on blank input. -/
theorem exists_haltsOnBlank_time_eq_finitaryBusyBeaverShift (n : ℕ) :
    ∃ M : FinitaryTM n, M.HaltsOnBlank ∧ M.time = finitaryBusyBeaverShift n := by
  obtain ⟨M, hM⟩ := exists_time_eq_finitaryBusyBeaverShift n
  by_cases hhalt : M.HaltsOnBlank
  · exact ⟨M, hhalt, hM⟩
  · exact ⟨finitaryHaltTM n, (finitaryHaltTM_haltsOnBlankWithUnary n).haltsOnBlank, by
      rw [finitaryHaltTM_time, ← hM, M.time_of_not_haltsOnBlank hhalt]⟩

/-- For every $n \in \mathbb{N}$, the classical unary Busy Beaver maximum
$\Sigma_{\mathrm{unary}}(n)$ is attained by an $n$-work-state finitary machine that actually halts
on blank input with unary output. -/
theorem exists_haltsOnBlankWithUnary_unaryScore_eq_unaryFinitaryBusyBeaverSigma (n : ℕ) :
    ∃ M : FinitaryTM n,
      M.HaltsOnBlankWithUnary ∧ M.unaryScore = unaryFinitaryBusyBeaverSigma n := by
  obtain ⟨M, hM⟩ := exists_unaryScore_eq_unaryFinitaryBusyBeaverSigma n
  by_cases hhalt : M.HaltsOnBlankWithUnary
  · exact ⟨M, hhalt, hM⟩
  · exact ⟨finitaryHaltTM n, finitaryHaltTM_haltsOnBlankWithUnary n, by
      rw [finitaryHaltTM_unaryScore, ← hM, M.unaryScore_of_not_haltsOnBlankWithUnary hhalt]⟩

end OutputTapeFinitaryEmbedding

section UnaryInducedFunctions

/-- Induced partial unary function $f^* : \mathbb{N} \rightharpoonup \mathbb{N}$ associated to a
partial binary-tape function $f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup
(\mathbb{N} \to \mathrm{Bool})$: defined on $x$ whenever $f(\widehat{x}) = \widehat{k}$ for some
(unique) $k \in \mathbb{N}$, returning that unique $k$. -/
noncomputable def unaryInducedPartFun (f : (ℕ → Bool) →. (ℕ → Bool)) : ℕ →. ℕ := fun x ↦
  { Dom := ∃ k : ℕ, unaryTape k ∈ f (unaryTape x)
    get := fun h ↦ Classical.choose h }

/-- Definitional equality for `unaryInducedPartFun`. -/
lemma unaryInducedPartFun_def (f : (ℕ → Bool) →. (ℕ → Bool)) :
    unaryInducedPartFun f = fun x ↦
      { Dom := ∃ k : ℕ, unaryTape k ∈ f (unaryTape x)
        get := fun h ↦ Classical.choose h } := rfl

/-- Characterization of the domain `(unaryInducedPartFun f x).Dom`. -/
@[simp, grind =] lemma unaryInducedPartFun_dom_iff (f : (ℕ → Bool) →. (ℕ → Bool)) (x : ℕ) :
    (unaryInducedPartFun f x).Dom ↔ ∃ k : ℕ, unaryTape k ∈ f (unaryTape x) := Iff.rfl

/-- Characterization of `(unaryInducedPartFun f x).get h` via `unaryTape_injective`. -/
@[simp] theorem unaryInducedPartFun_get_eq_iff {f : (ℕ → Bool) →. (ℕ → Bool)} {x k : ℕ}
    (h : (unaryInducedPartFun f x).Dom) :
    (unaryInducedPartFun f x).get h = k ↔ unaryTape k ∈ f (unaryTape x) := by
  have hspec : unaryTape (Classical.choose h) ∈ f (unaryTape x) := Classical.choose_spec h
  refine ⟨?_, fun hk ↦ unaryTape_injective (Part.mem_unique hspec hk)⟩
  rintro rfl; exact hspec

/-- A natural number $k$ belongs to `unaryInducedPartFun f x` iff
$\widehat{k} \in f(\widehat{x})$. -/
@[simp, grind =] theorem mem_unaryInducedPartFun_iff (f : (ℕ → Bool) →. (ℕ → Bool)) (x k : ℕ) :
    k ∈ unaryInducedPartFun f x ↔ unaryTape k ∈ f (unaryTape x) := by
  rw [Part.mem_eq]
  refine ⟨?_, fun hk ↦ ⟨⟨k, hk⟩, (unaryInducedPartFun_get_eq_iff ⟨k, hk⟩).mpr hk⟩⟩
  rintro ⟨h, rfl⟩; exact (unaryInducedPartFun_get_eq_iff h).mp rfl

/-- `unaryInducedPartFun f x = Part.some k` iff $\widehat{k} \in f(\widehat{x})$. -/
theorem unaryInducedPartFun_eq_some_iff (f : (ℕ → Bool) →. (ℕ → Bool)) (x k : ℕ) :
    unaryInducedPartFun f x = Part.some k ↔ unaryTape k ∈ f (unaryTape x) := by
  rw [Part.eq_some_iff, mem_unaryInducedPartFun_iff]

/-- `unaryInducedPartFun f x = Part.none` iff no unary tape $\widehat{k}$ belongs to
$f(\widehat{x})$. -/
theorem unaryInducedPartFun_eq_none_iff (f : (ℕ → Bool) →. (ℕ → Bool)) (x : ℕ) :
    unaryInducedPartFun f x = Part.none ↔ ∀ k : ℕ, unaryTape k ∉ f (unaryTape x) := by
  rw [Part.eq_none_iff]; simp only [mem_unaryInducedPartFun_iff]

/-- Predicate asserting that the induced unary partial function $f^*$ is total on $\mathbb{N}$. -/
def IsUnaryInducedTotal (f : (ℕ → Bool) →. (ℕ → Bool)) : Prop :=
  ∀ x : ℕ, ∃ k : ℕ, unaryTape k ∈ f (unaryTape x)

/-- Definitional equality for `IsUnaryInducedTotal`. -/
lemma isUnaryInducedTotal_def (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsUnaryInducedTotal f = (∀ x : ℕ, ∃ k : ℕ, unaryTape k ∈ f (unaryTape x)) := rfl

/-- Unfolding characterization of `IsUnaryInducedTotal`. -/
@[simp, grind =] lemma isUnaryInducedTotal_iff (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsUnaryInducedTotal f ↔ ∀ x : ℕ, ∃ k : ℕ, unaryTape k ∈ f (unaryTape x) := Iff.rfl

/-- Equivalence between `IsUnaryInducedTotal f` and everywhere-definedness of
`unaryInducedPartFun f`. -/
lemma isUnaryInducedTotal_iff_forall_dom (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsUnaryInducedTotal f ↔ ∀ x : ℕ, (unaryInducedPartFun f x).Dom := Iff.rfl

/-- Totalized evaluation of `unaryInducedPartFun f`: returns the unique $k$ with
$\widehat{k} \in f(\widehat{x})$ when `(unaryInducedPartFun f x).Dom` holds, and $0$ otherwise. -/
noncomputable def unaryInducedTotal (f : (ℕ → Bool) →. (ℕ → Bool)) (x : ℕ) : ℕ := by
  classical exact if h : (unaryInducedPartFun f x).Dom then (unaryInducedPartFun f x).get h else 0

/-- Definitional equality for `unaryInducedTotal`. -/
lemma unaryInducedTotal_def (f : (ℕ → Bool) →. (ℕ → Bool)) (x : ℕ) :
    unaryInducedTotal f x =
      (by classical exact
        if h : (unaryInducedPartFun f x).Dom then (unaryInducedPartFun f x).get h else 0) := rfl

/-- When `(unaryInducedPartFun f x).Dom`, `unaryInducedTotal f x` equals `.get h`. -/
theorem unaryInducedTotal_of_dom {f : (ℕ → Bool) →. (ℕ → Bool)} {x : ℕ}
    (h : (unaryInducedPartFun f x).Dom) :
    unaryInducedTotal f x = (unaryInducedPartFun f x).get h := by
  classical rw [unaryInducedTotal_def]; exact dite_eq_left h

/-- When `¬ (unaryInducedPartFun f x).Dom`, the totalized default `unaryInducedTotal f x` is $0$. -/
theorem unaryInducedTotal_of_not_dom {f : (ℕ → Bool) →. (ℕ → Bool)} {x : ℕ}
    (h : ¬ (unaryInducedPartFun f x).Dom) :
    unaryInducedTotal f x = 0 := by
  classical rw [unaryInducedTotal_def]; exact dite_eq_right h

/-- Guarded membership: whenever `(unaryInducedPartFun f x).Dom`, `unaryInducedTotal f x` belongs
to `unaryInducedPartFun f x`. -/
theorem unaryInducedTotal_mem_of_dom {f : (ℕ → Bool) →. (ℕ → Bool)} {x : ℕ}
    (h : (unaryInducedPartFun f x).Dom) :
    unaryInducedTotal f x ∈ unaryInducedPartFun f x := by
  rw [unaryInducedTotal_of_dom h]; exact Part.get_mem h

/-- Guarded tape membership under `(unaryInducedPartFun f x).Dom`. -/
theorem unaryTape_unaryInducedTotal_mem_of_dom {f : (ℕ → Bool) →. (ℕ → Bool)} {x : ℕ}
    (h : (unaryInducedPartFun f x).Dom) :
    unaryTape (unaryInducedTotal f x) ∈ f (unaryTape x) :=
  (mem_unaryInducedPartFun_iff f x _).mp (unaryInducedTotal_mem_of_dom h)

/-- Guarded tape membership under `IsUnaryInducedTotal f`: $\widehat{f^*(x)} \in f(\widehat{x})$
for every $x \in \mathbb{N}$. -/
theorem unaryTape_unaryInducedTotal_mem {f : (ℕ → Bool) →. (ℕ → Bool)}
    (hf : IsUnaryInducedTotal f) (x : ℕ) :
    unaryTape (unaryInducedTotal f x) ∈ f (unaryTape x) :=
  unaryTape_unaryInducedTotal_mem_of_dom (hf x)

/-- If $k \in \mathrm{unaryInducedPartFun}\, f\, x$, then `unaryInducedTotal f x = k`. -/
theorem unaryInducedTotal_eq_of_mem_partFun {f : (ℕ → Bool) →. (ℕ → Bool)} {x k : ℕ}
    (h : k ∈ unaryInducedPartFun f x) :
    unaryInducedTotal f x = k :=
  Part.mem_unique (unaryInducedTotal_mem_of_dom (Part.dom_iff_mem.mpr ⟨k, h⟩)) h

/-- If $\widehat{k} \in f(\widehat{x})$, then `unaryInducedTotal f x = k`. -/
theorem unaryInducedTotal_eq_of_mem {f : (ℕ → Bool) →. (ℕ → Bool)} {x k : ℕ}
    (h : unaryTape k ∈ f (unaryTape x)) :
    unaryInducedTotal f x = k :=
  unaryInducedTotal_eq_of_mem_partFun ((mem_unaryInducedPartFun_iff f x k).mpr h)

/-- The constant unary-tape partial function `PFun.lift (fun _ ↦ unaryTape k)` induces the total
constant function $x \mapsto k$. -/
@[simp] lemma unaryInducedTotal_const_unaryTape (k x : ℕ) :
    unaryInducedTotal (PFun.lift fun _ ↦ unaryTape k) x = k :=
  unaryInducedTotal_eq_of_mem (Part.mem_some (unaryTape k))

/-- Every constant unary-tape partial function satisfies `IsUnaryInducedTotal`. -/
lemma isUnaryInducedTotal_const_unaryTape (k : ℕ) :
    IsUnaryInducedTotal (PFun.lift fun _ ↦ unaryTape k) :=
  fun _ ↦ ⟨k, Part.mem_some (unaryTape k)⟩

/-- Positive witness for `IsUnaryInducedTotal` inside `IsITTMComputable`. -/
theorem exists_isUnaryInducedTotal :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), IsITTMComputable f ∧ IsUnaryInducedTotal f :=
  ⟨PFun.lift (fun _ ↦ unaryTape 0), isITTMComputable_const_blank,
    isUnaryInducedTotal_const_unaryTape 0⟩

/-- Negative witness for `IsUnaryInducedTotal` inside `IsITTMComputable`: `allZeroDetectorITTM3`
outputs $\neg \widehat{0}$ on $\widehat{0}$, which is not a unary tape. -/
theorem exists_not_isUnaryInducedTotal :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), IsITTMComputable f ∧ ¬ IsUnaryInducedTotal f := by
  refine ⟨allZeroDetectorITTM3.evalPartFun, isITTMComputable_allZeroDetector, fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := h 0
  rw [allZeroDetectorITTM3_evalPartFun_blank, Part.mem_some_iff] at hk
  have hcell := congrFun hk k; simp at hcell

end UnaryInducedFunctions

section ITTMUnaryComputabilityAndSemiDecidability

/-- Predicate asserting that a total unary function $g : \mathbb{N} \to \mathbb{N}$ is computable on
unary tapes by a $3$-tape ITTM: there exist $C \in \mathbb{N}$ and $M \in \mathrm{ITTM3}\, C$ such
that $\widehat{g(x)} \in M.\mathrm{evalPartFun}(\widehat{x})$ for every $x \in \mathbb{N}$. -/
def IsITTMComputableUnary (g : ℕ → ℕ) : Prop :=
  ∃ (C : ℕ) (M : ITTM3 C), ∀ x : ℕ, unaryTape (g x) ∈ M.evalPartFun (unaryTape x)

/-- Definitional equality for `IsITTMComputableUnary`. -/
lemma isITTMComputableUnary_def (g : ℕ → ℕ) :
    IsITTMComputableUnary g =
      (∃ (C : ℕ) (M : ITTM3 C), ∀ x : ℕ, unaryTape (g x) ∈ M.evalPartFun (unaryTape x)) := rfl

/-- Unfolding characterization of `IsITTMComputableUnary`. -/
@[simp, grind =] lemma isITTMComputableUnary_iff (g : ℕ → ℕ) :
    IsITTMComputableUnary g ↔
      ∃ (C : ℕ) (M : ITTM3 C), ∀ x : ℕ, unaryTape (g x) ∈ M.evalPartFun (unaryTape x) := Iff.rfl

/-- If $f$ is ITTM-computable and induces a total unary function, then `unaryInducedTotal f` is
ITTM-computable on unary tapes. -/
theorem isITTMComputableUnary_of_isITTMComputable {f : (ℕ → Bool) →. (ℕ → Bool)}
    (hf : IsITTMComputable f) (htot : IsUnaryInducedTotal f) :
    IsITTMComputableUnary (unaryInducedTotal f) := by
  rcases hf with ⟨C, M, rfl⟩
  exact ⟨C, M, fun x ↦ unaryTape_unaryInducedTotal_mem htot x⟩

/-- Exact equivalence between `IsITTMComputableUnary g` and being the total induced unary function
of some partial function $f \in IT\text{-}\mathcal{C}$ (`IsITTMComputable f`). -/
theorem isITTMComputableUnary_iff_exists_isITTMComputable (g : ℕ → ℕ) :
    IsITTMComputableUnary g ↔
      ∃ f : (ℕ → Bool) →. (ℕ → Bool),
        IsITTMComputable f ∧ IsUnaryInducedTotal f ∧ unaryInducedTotal f = g := by
  refine ⟨?_, fun ⟨f, hf, htot, hfg⟩ ↦ hfg ▸ isITTMComputableUnary_of_isITTMComputable hf htot⟩
  rintro ⟨C, M, hM⟩
  exact ⟨M.evalPartFun, ⟨C, M, rfl⟩, fun x ↦ ⟨g x, hM x⟩,
    funext fun x ↦ unaryInducedTotal_eq_of_mem (hM x)⟩

/-- Every constant function $x \mapsto k$ is $3$-tape ITTM-computable on unary tapes, witnessed by
`(finitaryWriteUnaryTM k).toITTM3Output`. -/
theorem isITTMComputableUnary_const (k : ℕ) : IsITTMComputableUnary (fun _ ↦ k) := by
  refine ⟨k, (finitaryWriteUnaryTM k).toITTM3Output, fun x ↦ ?_⟩
  simpa only [finitaryWriteUnaryTM_unaryScore] using
    (finitaryWriteUnaryTM k).unaryTape_mem_evalPartFun_toITTM3Output
      (finitaryWriteUnaryTM_haltsOnBlankWithUnary k) (unaryTape x)

/-- The constant zero function $x \mapsto 0$ belongs to `IsITTMComputableUnary`. -/
theorem isITTMComputableUnary_const_zero : IsITTMComputableUnary (fun _ ↦ 0) :=
  isITTMComputableUnary_const 0

/-- Positive witness for `IsITTMComputableUnary` (witnessed by $x \mapsto 1$). -/
theorem exists_isITTMComputableUnary : ∃ g : ℕ → ℕ, IsITTMComputableUnary g :=
  ⟨fun _ ↦ 1, isITTMComputableUnary_const 1⟩

/-- The set of $3$-tape ITTM-computable unary functions $g : \mathbb{N} \to \mathbb{N}$ is
countable, as it injects into $\bigsqcup_{C \in \mathbb{N}} \mathrm{ITTM3}\, C$. -/
theorem countable_setOf_isITTMComputableUnary :
    {g : ℕ → ℕ | IsITTMComputableUnary g}.Countable := by
  have : ∀ C : ℕ, Finite (ITTM3 C) := fun C ↦ Finite.of_fintype (ITTM3 C)
  let F : (Σ C : ℕ, ITTM3 C) → (ℕ → ℕ) := fun p ↦ unaryInducedTotal p.2.evalPartFun
  refine (Set.countable_range F).mono ?_
  rintro g ⟨C, M, hM⟩
  exact ⟨⟨C, M⟩, funext fun x ↦ unaryInducedTotal_eq_of_mem (hM x)⟩

/-- Negative witness for `IsITTMComputableUnary` by countability of
$\bigsqcup_{C \in \mathbb{N}} \mathrm{ITTM3}\, C$ versus uncountability of
$\mathbb{N} \to \mathbb{N}$. -/
theorem exists_not_isITTMComputableUnary : ∃ g : ℕ → ℕ, ¬ IsITTMComputableUnary g := by
  by_contra! hall
  have huniv : {g : ℕ → ℕ | IsITTMComputableUnary g} = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ hall g
  have : Countable (ℕ → ℕ) :=
    Set.countable_univ_iff.mp (huniv ▸ countable_setOf_isITTMComputableUnary)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨m, hm⟩ := he (fun n ↦ e n n + 1)
  exact Nat.succ_ne_self (e m m) (congrFun hm m).symm

/-- Predicate asserting that a subset $A \subseteq \mathbb{N}$ is ITTM-semi-decidable on unary
inputs: there exist $C \in \mathbb{N}$ and $M \in \mathrm{ITTM3}\, C$ such that $x \in A \iff
M.\mathrm{Halts}(\widehat{x})$ for all $x \in \mathbb{N}$. -/
def IsITTMSemiDecidableNat (A : Set ℕ) : Prop :=
  ∃ (C : ℕ) (M : ITTM3 C), ∀ x : ℕ, x ∈ A ↔ M.Halts (unaryTape x)

/-- Definitional equality for `IsITTMSemiDecidableNat`. -/
lemma isITTMSemiDecidableNat_def (A : Set ℕ) :
    IsITTMSemiDecidableNat A =
      (∃ (C : ℕ) (M : ITTM3 C), ∀ x : ℕ, x ∈ A ↔ M.Halts (unaryTape x)) := rfl

/-- Unfolding characterization of `IsITTMSemiDecidableNat`. -/
@[simp, grind =] lemma isITTMSemiDecidableNat_iff (A : Set ℕ) :
    IsITTMSemiDecidableNat A ↔
      ∃ (C : ℕ) (M : ITTM3 C), ∀ x : ℕ, x ∈ A ↔ M.Halts (unaryTape x) := Iff.rfl

/-- The empty subset $\emptyset \subseteq \mathbb{N}$ is ITTM-semi-decidable, witnessed by
`loopITTM3`. -/
theorem isITTMSemiDecidableNat_empty : IsITTMSemiDecidableNat ∅ :=
  ⟨0, loopITTM3, fun x ↦ iff_of_false (Set.notMem_empty x) (not_halts_loopITTM3 (unaryTape x))⟩

/-- The full subset $\mathbb{N}$ (`Set.univ`) is ITTM-semi-decidable, witnessed by
`default : ITTM3 0`. -/
theorem isITTMSemiDecidableNat_univ : IsITTMSemiDecidableNat Set.univ := by
  refine ⟨0, default, fun x ↦ ?_⟩
  simp only [Set.mem_univ, true_iff, ITTM3.halts_iff]
  exact ⟨0, by rw [ITTM3.evalConfig_zero]; rfl⟩

/-- The collection of ITTM-semi-decidable subsets of $\mathbb{N}$ is countable. -/
theorem countable_setOf_isITTMSemiDecidableNat :
    {A : Set ℕ | IsITTMSemiDecidableNat A}.Countable := by
  have : ∀ C : ℕ, Finite (ITTM3 C) := fun C ↦ Finite.of_fintype (ITTM3 C)
  let F : (Σ C : ℕ, ITTM3 C) → Set ℕ := fun p ↦ {x : ℕ | p.2.Halts (unaryTape x)}
  refine (Set.countable_range F).mono ?_
  rintro A ⟨C, M, hM⟩
  exact ⟨⟨C, M⟩, Set.ext fun x ↦ (hM x).symm⟩

/-- Positive witness for `IsITTMSemiDecidableNat`. -/
theorem exists_isITTMSemiDecidableNat : ∃ A : Set ℕ, IsITTMSemiDecidableNat A :=
  ⟨Set.univ, isITTMSemiDecidableNat_univ⟩

/-- Negative witness for `IsITTMSemiDecidableNat` by Cantor diagonalization over
$\bigsqcup_{C \in \mathbb{N}} \mathrm{ITTM3}\, C$. -/
theorem exists_not_isITTMSemiDecidableNat : ∃ A : Set ℕ, ¬ IsITTMSemiDecidableNat A := by
  by_contra! hall
  have huniv : {A : Set ℕ | IsITTMSemiDecidableNat A} = Set.univ :=
    Set.eq_univ_of_forall fun A ↦ hall A
  have : Countable (Set ℕ) :=
    Set.countable_univ_iff.mp (huniv ▸ countable_setOf_isITTMSemiDecidableNat)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- Predicate asserting that a binary relation $R \subseteq \mathbb{N} \times \mathbb{N}$ is
ITTM-semi-decidable via Cantor pairing (`Nat.unpair`): $\{k \in \mathbb{N} \mid
\mathrm{Nat.unpair}\, k \in R\}$ is ITTM-semi-decidable. -/
def IsITTMSemiDecidableRel (R : Set (ℕ × ℕ)) : Prop :=
  IsITTMSemiDecidableNat {k : ℕ | Nat.unpair k ∈ R}

/-- Definitional equality for `IsITTMSemiDecidableRel`. -/
lemma isITTMSemiDecidableRel_def (R : Set (ℕ × ℕ)) :
    IsITTMSemiDecidableRel R = IsITTMSemiDecidableNat {k : ℕ | Nat.unpair k ∈ R} := rfl

/-- Unfolding characterization of `IsITTMSemiDecidableRel`. -/
@[simp, grind =] lemma isITTMSemiDecidableRel_iff (R : Set (ℕ × ℕ)) :
    IsITTMSemiDecidableRel R ↔ IsITTMSemiDecidableNat {k : ℕ | Nat.unpair k ∈ R} := Iff.rfl

/-- Characterization of `IsITTMSemiDecidableRel` directly in terms of Cantor pairing `Nat.pair`
and halting of a $3$-tape ITTM on `unaryTape (Nat.pair p.1 p.2)`. -/
theorem isITTMSemiDecidableRel_iff_exists_ittm3 (R : Set (ℕ × ℕ)) :
    IsITTMSemiDecidableRel R ↔
      ∃ (C : ℕ) (M : ITTM3 C),
        ∀ p : ℕ × ℕ, p ∈ R ↔ M.Halts (unaryTape (Nat.pair p.1 p.2)) := by
  rw [isITTMSemiDecidableRel_iff, isITTMSemiDecidableNat_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, M, hM⟩
    exact ⟨C, M, fun p ↦ by
      simpa only [Set.mem_ofPred_eq, Nat.unpair_pair] using hM (Nat.pair p.1 p.2)⟩
  · rintro ⟨C, M, hM⟩
    exact ⟨C, M, fun k ↦ by
      simpa only [Set.mem_ofPred_eq, Nat.pair_unpair] using hM (Nat.unpair k)⟩

/-- The empty relation $\emptyset \subseteq \mathbb{N} \times \mathbb{N}$ is
ITTM-semi-decidable. -/
theorem isITTMSemiDecidableRel_empty : IsITTMSemiDecidableRel ∅ :=
  isITTMSemiDecidableNat_empty

/-- The full relation `Set.univ` on $\mathbb{N} \times \mathbb{N}$ is ITTM-semi-decidable. -/
theorem isITTMSemiDecidableRel_univ : IsITTMSemiDecidableRel Set.univ :=
  isITTMSemiDecidableNat_univ

/-- The collection of ITTM-semi-decidable relations on $\mathbb{N} \times \mathbb{N}$ is
countable. -/
theorem countable_setOf_isITTMSemiDecidableRel :
    {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R}.Countable := by
  refine countable_setOf_isITTMSemiDecidableNat.preimage_of_injOn ?_
  intro R₁ _ R₂ _ hEq
  ext p
  simpa only [Set.mem_ofPred_eq, Nat.unpair_pair] using Set.ext_iff.mp hEq (Nat.pair p.1 p.2)

/-- Positive witness for `IsITTMSemiDecidableRel`. -/
theorem exists_isITTMSemiDecidableRel : ∃ R : Set (ℕ × ℕ), IsITTMSemiDecidableRel R :=
  ⟨Set.univ, isITTMSemiDecidableRel_univ⟩

/-- Negative witness for `IsITTMSemiDecidableRel` via Cantor pairing and
`exists_not_isITTMSemiDecidableNat`. -/
theorem exists_not_isITTMSemiDecidableRel : ∃ R : Set (ℕ × ℕ), ¬ IsITTMSemiDecidableRel R := by
  obtain ⟨A, hA⟩ := exists_not_isITTMSemiDecidableNat
  refine ⟨{p : ℕ × ℕ | Nat.pair p.1 p.2 ∈ A}, fun hR ↦ hA ?_⟩
  rw [isITTMSemiDecidableRel_iff] at hR
  have heq : {k : ℕ | Nat.unpair k ∈ {p : ℕ × ℕ | Nat.pair p.1 p.2 ∈ A}} = A := by
    ext k; simp only [Set.mem_ofPred_eq, Nat.pair_unpair]
  rwa [heq] at hR

end ITTMUnaryComputabilityAndSemiDecidability
