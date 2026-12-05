module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale

import PaperLib.Computability.AlgorithmicRandomness.CylinderMartingale
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise

/-!
# Bottom-Up Supermartingale Envelopes and Levin's Optimal Left-C.E. Supermartingale

Bottom-up rational tree-supermartingale envelopes, universal enumeration of root-bounded left-c.e.
supermartingales, and Levin's multiplicatively optimal left-c.e. supermartingale on `List Bool`:

- **Bottom-up operator and horizon-$N$ envelope**: `Computability.bottomUpEnvelopeAux`
  ($\mathcal{B}(t, r, \sigma)$) and `Computability.horizonSuperEnvelope` ($\widehat{t}_N$), with
  tree-supermartingale structure, domination when $t(\sigma) \le 0$ ($|\sigma| > N$), leastness,
  horizon invariance ($\widehat{t}_M = \widehat{t}_N$ for $N \le M$), and computability.
- **Finite bet-table specialization**: `Computability.baseLower` ($t_L$) and
  `Computability.superEnvelope` ($\widehat{t}_L := \widehat{(t_L)}_{N_L}$), with computability and
  list-inclusion monotonicity.
- **Universal enumeration**: `Computability.stageBetPair`, `Computability.trimmedBetList`, and
  `Computability.enumCESupermartingale` ($d^{(e)}$), enumerating all left-c.e. supermartingales
  with $d(\varepsilon) \le 1$ (`Computability.exists_enumCESupermartingale_eq_of_nil_le_one`).
- **Levin's optimal left-c.e. supermartingale**: `Computability.optimalCESupermartingale`
  ($d_{\mathrm{univ}}(\sigma) := \sum_{e=0}^\infty 2^{-(e+1)} d^{(e)}(\sigma)$), satisfying
  $0 < d_{\mathrm{univ}}(\varepsilon) \le 1$ and multiplicative universality.

## Main declarations

- `Computability.bottomUpEnvelopeAux`, `Computability.horizonSuperEnvelope`,
  `Computability.isSupermartingale_horizonSuperEnvelope`,
  `Computability.horizonSuperEnvelope_le_of_isSupermartingale`,
  `Computability.horizonSuperEnvelope_eq_of_le`, `Computability.computable_bottomUpEnvelopeAux`,
  `Computability.computable_horizonSuperEnvelope`.
- `Computability.baseLower`, `Computability.superEnvelope`, `Computability.computable_baseLower`,
  `Computability.isSupermartingale_superEnvelope`, `Computability.superEnvelope_mono`,
  `Computability.superEnvelope_le_of_isSupermartingale`, `Computability.computable_superEnvelope`.
- `Computability.stageBetPair`, `Computability.trimmedBetList`,
  `Computability.enumCESupermartingale`, `Computability.isCESupermartingale_enumCESupermartingale`,
  `Computability.exists_enumCESupermartingale_eq_of_nil_le_one`.
- `Computability.optimalCESupermartingale`, `Computability.summable_optimalCESupermartingale`,
  `Computability.isCESupermartingale_optimalCESupermartingale`,
  `Computability.optimalCESupermartingale_nil_pos`,
  `Computability.optimalCESupermartingale_nil_le_one`,
  `Computability.exists_pos_mul_le_optimalCESupermartingale`,
  `Computability.isMartinLofRandom_iff_not_succeedsOn_optimalCESupermartingale`,
  `Computability.succeedsOn_optimalCESupermartingale_iff_not_isMartinLofRandom`,
  `Computability.succeedsOn_optimalCESupermartingale_const_false`.
-/

@[expose] public section

namespace Computability

section BottomUpEnvelope
private lemma computable_ratLeDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact hfle.of_eq fun p ↦ Bool.eq_iff_iff.mpr
    ((Eq.to_iff (congr_fun heq p)).symm.trans decide_eq_true_iff.symm)

private lemma computable_ratMax : Computable₂ (max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computable_ratLeDecide Computable.snd Computable.fst).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only; rw [max_def]; by_cases h : a ≤ b <;> simp [h]

private lemma map_range_eq_natRec {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = Nat.rec [] (fun i acc ↦ acc ++ [f i]) n := by
  induction n with | zero => rfl | succ n ih => simp [List.range_succ, ih]

private lemma computable_map_listRange {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {g : α → ℕ → β} (hn : Computable n) (hg : Computable₂ g) :
    Computable (fun a ↦ (List.range (n a)).map (g a)) :=
  (Computable.nat_rec hn (Computable.const []) (Computable.list_concat.comp
    (Computable.snd.comp Computable.snd)
    (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a ↦ (map_range_eq_natRec (g a) (n a)).symm

private lemma symm_binaryWordEquiv_succ_lt (w : List Bool) :
    binaryWordEquiv.symm w + 1 < 2 ^ (w.length + 1) := by
  induction w with | nil => simp | cons b _ _ => cases b <;> simp [Nat.pow_succ'] <;> omega

/-- The $r$-step bottom-up rational dynamic-programming operator $\mathcal{B}(t, r, \sigma)$. -/
def bottomUpEnvelopeAux (t : List Bool → ℚ) : ℕ → List Bool → ℚ
  | 0, σ => max (t σ) 0
  | r + 1, σ => max (t σ)
      ((bottomUpEnvelopeAux t r (σ ++ [false]) + bottomUpEnvelopeAux t r (σ ++ [true])) / 2)

/-- Base case of `bottomUpEnvelopeAux` at depth `0`: `max (t σ) 0`. -/
@[simp, grind =] lemma bottomUpEnvelopeAux_zero (t : List Bool → ℚ) (σ : List Bool) :
    bottomUpEnvelopeAux t 0 σ = max (t σ) 0 := rfl

/-- Recursive step of `bottomUpEnvelopeAux` at `r + 1` taking the maximum with the child average. -/
@[simp, grind =] lemma bottomUpEnvelopeAux_succ (t : List Bool → ℚ) (r : ℕ) (σ : List Bool) :
    bottomUpEnvelopeAux t (r + 1) σ = max (t σ)
      ((bottomUpEnvelopeAux t r (σ ++ [false]) + bottomUpEnvelopeAux t r (σ ++ [true])) / 2) := rfl

/-- Every iterate `bottomUpEnvelopeAux t r σ` is nonnegative. -/
theorem bottomUpEnvelopeAux_nonneg (t : List Bool → ℚ) (r : ℕ) (σ : List Bool) :
    0 ≤ bottomUpEnvelopeAux t r σ := by
  induction r generalizing σ with | zero => exact le_max_right (t σ) 0 | succ r ih =>
    exact (div_nonneg (add_nonneg (ih (σ ++ [false])) (ih (σ ++ [true]))) zero_le_two).trans
      (le_max_right _ _)

/-- Every iterate `bottomUpEnvelopeAux t r σ` dominates `t σ`. -/
theorem le_bottomUpEnvelopeAux (t : List Bool → ℚ) (r : ℕ) (σ : List Bool) :
    t σ ≤ bottomUpEnvelopeAux t r σ := by cases r <;> exact le_max_left _ _

private lemma bottomUpEnvelopeAux_le_of_isSupermartingale {t : List Bool → ℚ} {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ) :
    ∀ (r : ℕ) (σ : List Bool), (bottomUpEnvelopeAux t r σ : ℝ) ≤ d σ
  | 0, σ => by
    rw [bottomUpEnvelopeAux_zero, Rat.cast_max, Rat.cast_zero]; exact max_le (hdom σ) (hd.nonneg σ)
  | r + 1, σ => by
    rw [bottomUpEnvelopeAux_succ, Rat.cast_max]; refine max_le (hdom σ) ?_
    have hstep := hd.step_le σ
    have hf := bottomUpEnvelopeAux_le_of_isSupermartingale hd hdom r (σ ++ [false])
    have ht := bottomUpEnvelopeAux_le_of_isSupermartingale hd hdom r (σ ++ [true])
    push_cast; linarith

private def bottomUpTable (t : List Bool → ℚ) (B : ℕ) : ℕ → List ℚ
  | 0 => (List.range B).map fun i ↦ max (t (binaryWordEquiv i)) 0
  | r + 1 =>
    let prev := bottomUpTable t B r
    (List.range B).map fun i ↦ let τ := binaryWordEquiv i
      max (t τ) ((prev.getD (binaryWordEquiv.symm (τ ++ [false])) 0 +
        prev.getD (binaryWordEquiv.symm (τ ++ [true])) 0) / 2)

private lemma getD_bottomUpTable (t : List Bool → ℚ) (B : ℕ) :
    ∀ (r : ℕ) {τ : List Bool}, 2 ^ (τ.length + r + 1) ≤ B →
      (bottomUpTable t B r).getD (binaryWordEquiv.symm τ) 0 = bottomUpEnvelopeAux t r τ
  | 0, τ, hB => by
    have hi := lt_of_lt_of_le (Nat.lt_of_succ_lt (by simpa using symm_binaryWordEquiv_succ_lt τ)) hB
    simp [bottomUpTable, List.getD_eq_getElem?_getD, hi]
  | r + 1, τ, hB => by
    have hi := lt_of_lt_of_le (Nat.lt_of_succ_lt (symm_binaryWordEquiv_succ_lt τ))
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans hB)
    have hb (b : Bool) : 2 ^ ((τ ++ [b]).length + r + 1) ≤ B := by
      have heq : (τ ++ [b]).length + r + 1 = τ.length + (r + 1) + 1 := by
        rw [List.length_append, List.length_singleton]; omega
      exact heq ▸ hB
    dsimp only [bottomUpTable]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, binaryWordEquiv.apply_symm_apply,
      getD_bottomUpTable t B r (hb false), getD_bottomUpTable t B r (hb true),
      bottomUpEnvelopeAux_succ]

private lemma computable_bottomUpEnvelopeAux_prod {α : Type*} [Primcodable α]
    {t : α → List Bool → ℚ} (ht : Computable₂ t) :
    Computable (fun p : (α × ℕ) × List Bool ↦ bottomUpEnvelopeAux (t p.1.1) p.1.2 p.2) := by
  have hinit : Computable (fun p : (α × ℕ) × ℕ ↦
      (List.range p.1.2).map fun i ↦ max (t p.1.1 (binaryWordEquiv i)) 0) :=
    computable_map_listRange (Computable.snd.comp Computable.fst) (Computable₂.mk <|
      (computable_ratMax.comp (ht.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (computable_binaryWordEquiv.comp Computable.snd))
        (Computable.const (0 : ℚ))).of_eq fun _ ↦ rfl)
  let stepVal (q : ((α × ℕ) × ℕ) × (ℕ × List ℚ)) (i : ℕ) : ℚ := let τ := binaryWordEquiv i
    max (t q.1.1.1 τ) ((q.2.2.getD (binaryWordEquiv.symm (τ ++ [false])) 0 +
      q.2.2.getD (binaryWordEquiv.symm (τ ++ [true])) 0) / 2)
  have hprev : Computable (fun r : (((α × ℕ) × ℕ) × (ℕ × List ℚ)) × ℕ ↦ r.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hτ : Computable (fun r : (((α × ℕ) × ℕ) × (ℕ × List ℚ)) × ℕ ↦ binaryWordEquiv r.2) :=
    computable_binaryWordEquiv.comp Computable.snd
  have hget (b : Bool) := (Primrec.list_getD (0 : ℚ)).to_comp.comp hprev
    (computable_binaryWordEquiv_symm.comp (Computable.list_concat.comp hτ (Computable.const b)))
  have hstepVal : Computable₂ stepVal := Computable₂.mk <| (computable_ratMax.comp
    (ht.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))) hτ)
    (computable_rat_div.comp (computable_rat_add.comp (hget false) (hget true))
      (Computable.const (2 : ℚ)))).of_eq fun _ ↦ rfl
  have hstep : Computable₂ (fun (a : (α × ℕ) × ℕ) (b : ℕ × List ℚ) ↦
      (List.range a.1.2).map (stepVal (a, b))) := Computable₂.mk <|
    (computable_map_listRange (Computable.snd.comp (Computable.fst.comp Computable.fst))
      hstepVal).of_eq fun _ ↦ rfl
  have htab : Computable (fun p : (α × ℕ) × ℕ ↦ bottomUpTable (t p.1.1) p.1.2 p.2) := by
    refine (Computable.nat_rec Computable.snd hinit hstep).of_eq fun p ↦ ?_
    induction p.2 with | zero => rfl | succ _ ih => dsimp only [bottomUpTable]; rw [ih]
  have hB : Primrec (fun p : (α × ℕ) × List Bool ↦ 2 ^ (p.2.length + p.1.2 + 1)) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
  exact ((Primrec.list_getD (0 : ℚ)).to_comp.comp
    (htab.comp (((Computable.fst.comp Computable.fst).pair hB.to_comp).pair
      (Computable.snd.comp Computable.fst)))
    (computable_binaryWordEquiv_symm.comp Computable.snd)).of_eq fun p ↦
    getD_bottomUpTable (t p.1.1) _ p.1.2 le_rfl

/-- When `t : List Bool → ℚ` is computable, `bottomUpEnvelopeAux t` is computable in `(r, σ)`. -/
theorem computable_bottomUpEnvelopeAux {t : List Bool → ℚ} (ht : Computable t) :
    Computable₂ (bottomUpEnvelopeAux t) :=
  Computable₂.mk <| ((computable_bottomUpEnvelopeAux_prod (α := Unit) (t := fun _ ↦ t)
    (Computable₂.mk <| (ht.comp Computable.snd).of_eq fun _ ↦ rfl)).comp
    (((Computable.const ()).pair Computable.fst).pair Computable.snd)).of_eq fun _ ↦ rfl

/-- Horizon-$N$ bottom-up supermartingale envelope $\widehat{t}_N : \mathrm{List}\,\mathrm{Bool} \to
\mathbb{Q}$ (`bottomUpEnvelopeAux t (N - σ.length) σ` for `σ.length ≤ N`, `0` above). -/
def horizonSuperEnvelope (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) : ℚ :=
  if σ.length ≤ N then bottomUpEnvelopeAux t (N - σ.length) σ else 0

/-- Definitional characterization of `Computability.horizonSuperEnvelope`. -/
lemma horizonSuperEnvelope_def (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) :
    horizonSuperEnvelope t N σ =
      if σ.length ≤ N then bottomUpEnvelopeAux t (N - σ.length) σ else 0 := rfl

/-- For `σ.length ≤ N`, `horizonSuperEnvelope t N σ = bottomUpEnvelopeAux t (N - σ.length) σ`. -/
lemma horizonSuperEnvelope_of_le (t : List Bool → ℚ) {N : ℕ} {σ : List Bool} (h : σ.length ≤ N) :
    horizonSuperEnvelope t N σ = bottomUpEnvelopeAux t (N - σ.length) σ := by
  simp [horizonSuperEnvelope_def, h]

/-- Beyond the horizon (`N < σ.length`), `horizonSuperEnvelope t N σ` vanishes. -/
@[simp, grind =] lemma horizonSuperEnvelope_of_lt (t : List Bool → ℚ) {N : ℕ} {σ : List Bool}
    (h : N < σ.length) : horizonSuperEnvelope t N σ = 0 := by
  simp [horizonSuperEnvelope_def, not_le.mpr h]

/-- Every value `horizonSuperEnvelope t N σ` is nonnegative. -/
theorem horizonSuperEnvelope_nonneg (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) :
    0 ≤ horizonSuperEnvelope t N σ := by
  rw [horizonSuperEnvelope_def]; split_ifs; exacts [bottomUpEnvelopeAux_nonneg t _ σ, le_rfl]

/-- Whenever `t σ ≤ 0` for all `N < σ.length`, `horizonSuperEnvelope t N` dominates `t`. -/
theorem le_horizonSuperEnvelope {t : List Bool → ℚ} {N : ℕ}
    (ht : ∀ σ : List Bool, N < σ.length → t σ ≤ 0) (σ : List Bool) :
    t σ ≤ horizonSuperEnvelope t N σ := by
  by_cases h : σ.length ≤ N
  · rw [horizonSuperEnvelope_of_le t h]; exact le_bottomUpEnvelopeAux t (N - σ.length) σ
  · rw [horizonSuperEnvelope_of_lt t (not_le.mp h)]; exact ht σ (not_le.mp h)

/-- Coercing `horizonSuperEnvelope t N` to `ℝ` yields a tree supermartingale. -/
theorem isSupermartingale_horizonSuperEnvelope (t : List Bool → ℚ) (N : ℕ) :
    IsSupermartingale (fun σ ↦ (horizonSuperEnvelope t N σ : ℝ)) := by
  refine isSupermartingale_iff.mpr
    ⟨fun σ ↦ Rat.cast_nonneg.mpr (horizonSuperEnvelope_nonneg t N σ), fun σ ↦ ?_⟩
  by_cases hlt : σ.length < N
  · have hle_b (b : Bool) : (σ ++ [b]).length ≤ N := by
      rw [List.length_append, List.length_singleton]; omega
    have hrat : (horizonSuperEnvelope t N (σ ++ [false]) +
        horizonSuperEnvelope t N (σ ++ [true])) / 2 ≤ horizonSuperEnvelope t N σ := by
      rw [horizonSuperEnvelope_of_le t hlt.le, horizonSuperEnvelope_of_le t (hle_b false),
        horizonSuperEnvelope_of_le t (hle_b true),
        show N - σ.length = (N - (σ.length + 1)) + 1 by omega, bottomUpEnvelopeAux_succ]
      simp only [List.length_append, List.length_singleton]; exact le_max_right _ _
    have hreal : ((horizonSuperEnvelope t N (σ ++ [false]) : ℝ) +
        (horizonSuperEnvelope t N (σ ++ [true]) : ℝ)) / 2 ≤
        (horizonSuperEnvelope t N σ : ℝ) := by exact_mod_cast hrat
    linarith
  · have hgt_b (b : Bool) : N < (σ ++ [b]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [horizonSuperEnvelope_of_lt t (hgt_b false), horizonSuperEnvelope_of_lt t (hgt_b true)]
    have hnn : (0 : ℝ) ≤ (horizonSuperEnvelope t N σ : ℝ) :=
      Rat.cast_nonneg.mpr (horizonSuperEnvelope_nonneg t N σ)
    push_cast; linarith

/-- Pointwise leastness of `horizonSuperEnvelope t N` below any tree supermartingale above `t`. -/
theorem horizonSuperEnvelope_le_of_isSupermartingale {t : List Bool → ℚ} {N : ℕ}
    {d : List Bool → ℝ} (hd : IsSupermartingale d) (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ)
    (σ : List Bool) : (horizonSuperEnvelope t N σ : ℝ) ≤ d σ := by
  by_cases h : σ.length ≤ N
  · rw [horizonSuperEnvelope_of_le t h]
    exact bottomUpEnvelopeAux_le_of_isSupermartingale hd hdom (N - σ.length) σ
  · rw [horizonSuperEnvelope_of_lt t (not_le.mp h), Rat.cast_zero]; exact hd.nonneg σ

/-- **Horizon invariance**: `horizonSuperEnvelope t M = horizonSuperEnvelope t N` (`N ≤ M`). -/
theorem horizonSuperEnvelope_eq_of_le {t : List Bool → ℚ} {N M : ℕ}
    (ht : ∀ σ : List Bool, N < σ.length → t σ ≤ 0) (hle : N ≤ M) :
    horizonSuperEnvelope t M = horizonSuperEnvelope t N := by
  funext σ
  have hle₁ : (horizonSuperEnvelope t M σ : ℝ) ≤ (horizonSuperEnvelope t N σ : ℝ) :=
    horizonSuperEnvelope_le_of_isSupermartingale (isSupermartingale_horizonSuperEnvelope t N)
      (fun τ ↦ Rat.cast_le.mpr (le_horizonSuperEnvelope ht τ)) σ
  have htM : ∀ τ : List Bool, M < τ.length → t τ ≤ 0 := fun τ hM ↦ ht τ (lt_of_le_of_lt hle hM)
  have hle₂ : (horizonSuperEnvelope t N σ : ℝ) ≤ (horizonSuperEnvelope t M σ : ℝ) :=
    horizonSuperEnvelope_le_of_isSupermartingale (isSupermartingale_horizonSuperEnvelope t M)
      (fun τ ↦ Rat.cast_le.mpr (le_horizonSuperEnvelope htM τ)) σ
  exact_mod_cast le_antisymm hle₁ hle₂

private lemma computable_horizonSuperEnvelope_of_computable {α : Type*} [Primcodable α]
    {t : α → List Bool → ℚ} (ht : Computable₂ t) {N : α → ℕ} (hN : Computable N) :
    Computable₂ (fun a σ ↦ horizonSuperEnvelope (t a) (N a) σ) := by
  have hNA : Computable (fun p : α × List Bool ↦ N p.1) := hN.comp Computable.fst
  have hlen := (Primrec.list_length.comp (Primrec.snd : Primrec (@Prod.snd α (List Bool)))).to_comp
  have hcond := Primrec.nat_le.decide.to_comp.comp hlen hNA
  have htrue := (computable_bottomUpEnvelopeAux_prod ht).comp
    ((Computable.fst.pair (Primrec.nat_sub.to_comp.comp hNA hlen)).pair Computable.snd)
  refine Computable₂.mk <| (Computable.cond hcond htrue (Computable.const (0 : ℚ))).of_eq
    fun ⟨a, σ⟩ ↦ ?_
  dsimp only [horizonSuperEnvelope]; by_cases h : σ.length ≤ N a <;> simp [h]

/-- When `t : List Bool → ℚ` is computable, `horizonSuperEnvelope t` is computable in `(N, σ)`. -/
theorem computable_horizonSuperEnvelope {t : List Bool → ℚ} (ht : Computable t) :
    Computable₂ (horizonSuperEnvelope t) :=
  computable_horizonSuperEnvelope_of_computable (t := fun _ ↦ t)
    (Computable₂.mk <| (ht.comp Computable.snd).of_eq fun _ ↦ rfl) Computable.id

/-- Finite rational lower-bound table $t_L(\sigma)$ of `xs : List (List Bool × ℚ)`. -/
def baseLower (xs : List (List Bool × ℚ)) (σ : List Bool) : ℚ :=
  xs.foldr (fun p acc ↦ if p.1 = σ then max p.2 acc else acc) 0

/-- Definitional characterization of `Computability.baseLower`. -/
lemma baseLower_def (xs : List (List Bool × ℚ)) (σ : List Bool) :
    baseLower xs σ = xs.foldr (fun p acc ↦ if p.1 = σ then max p.2 acc else acc) 0 := rfl

/-- The empty bet table `[]` yields identically `0` under `baseLower`. -/
@[simp, grind =] lemma baseLower_nil (σ : List Bool) : baseLower [] σ = 0 := rfl

/-- Prepending a bet pair `p` updates `baseLower` at `p.1` by taking the maximum with `p.2`. -/
@[simp, grind =] lemma baseLower_cons (p : List Bool × ℚ) (xs : List (List Bool × ℚ))
    (σ : List Bool) :
    baseLower (p :: xs) σ = if p.1 = σ then max p.2 (baseLower xs σ) else baseLower xs σ := rfl

/-- Every entry of `baseLower xs` is nonnegative. -/
theorem baseLower_nonneg (xs : List (List Bool × ℚ)) (σ : List Bool) : 0 ≤ baseLower xs σ := by
  induction xs with | nil => exact le_rfl | cons _ _ ih =>
    rw [baseLower_cons]; split_ifs; exacts [ih.trans (le_max_right _ _), ih]

/-- Every pair `(σ, q) ∈ xs` satisfies `q ≤ baseLower xs σ`. -/
theorem le_baseLower_of_mem {xs : List (List Bool × ℚ)} {σ : List Bool} {q : ℚ}
    (h : (σ, q) ∈ xs) : q ≤ baseLower xs σ := by
  induction xs with | nil => simp at h | cons _ _ ih =>
    rcases List.mem_cons.mp h with rfl | hm; · simp
    rw [baseLower_cons]; split_ifs; exacts [(ih hm).trans (le_max_right _ _), ih hm]

/-- Beyond the support horizon `maxLenList (xs.map Prod.fst)`, `baseLower xs` vanishes. -/
theorem baseLower_eq_zero_of_lt_length {xs : List (List Bool × ℚ)} {σ : List Bool}
    (h : maxLenList (xs.map Prod.fst) < σ.length) : baseLower xs σ = 0 := by
  induction xs with | nil => rfl | cons _ _ ih =>
    rw [List.map_cons, maxLenList_cons] at h
    rw [baseLower_cons, ite_eq_right_iff.mpr fun heq ↦ False.elim (by subst heq; omega),
      ih (lt_of_le_of_lt (le_max_right _ _) h)]

/-- `Computability.baseLower` is computable jointly in `(xs, σ)`. -/
theorem computable_baseLower : Computable₂ baseLower := by
  let rev (a : List (List Bool × ℚ) × List Bool) : List (List Bool × ℚ) := a.1.reverse
  have hrev : Computable rev := Computable.list_reverse.comp Computable.fst
  let stepFn (σ : List Bool) (p : List Bool × ℚ) (acc : ℚ) : ℚ :=
    if p.1 = σ then max p.2 acc else acc
  have heq : Computable (fun q : (List (List Bool × ℚ) × List Bool) × ((List Bool × ℚ) × ℚ) ↦
      decide (q.2.1.1 = q.1.2)) := (Primrec.eq.decide.comp
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst)).to_comp
  have hmax := computable_ratMax.comp (Computable.snd.comp (Computable.fst.comp
    (Computable.snd : Computable (@Prod.snd (List (List Bool × ℚ) × List Bool)
      ((List Bool × ℚ) × ℚ))))) (Computable.snd.comp Computable.snd)
  have hstepFn : Computable (fun q : (List (List Bool × ℚ) × List Bool) × ((List Bool × ℚ) × ℚ) ↦
      stepFn q.1.2 q.2.1 q.2.2) :=
    (Computable.cond heq hmax (Computable.snd.comp Computable.snd)).of_eq fun ⟨a, bs⟩ ↦ by
      dsimp only [stepFn]; by_cases h : bs.1.1 = a.2 <;> simp [h]
  have hrecStep := Computable.option_casesOn (α := (List (List Bool × ℚ) × List Bool) × (ℕ × ℚ))
    (Computable.list_getElem?.comp (hrev.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd) (hstepFn.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂
  refine Computable₂.mk <| (Computable.nat_rec (Computable.list_length.comp hrev)
    (Computable.const (0 : ℚ)) hrecStep.to₂).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (0 : ℚ) (fun i ih ↦ Option.casesOn (rev a)[i]? ih fun p ↦ stepFn a.2 p ih) k =
        ((rev a).take k).foldl (fun acc p ↦ stepFn a.2 p acc) 0 by
    have hfin := this (rev a).length; rwa [List.take_length, List.foldl_reverse] at hfin
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only; rw [ih]; by_cases hk : k < (rev a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · have hle : (rev a).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

/-- Least rational supermartingale envelope $\widehat{t}_L := \widehat{(t_L)}_{N_L}$ of `xs`. -/
def superEnvelope (xs : List (List Bool × ℚ)) : List Bool → ℚ :=
  horizonSuperEnvelope (baseLower xs) (maxLenList (xs.map Prod.fst))

/-- Definitional characterization of `Computability.superEnvelope`. -/
lemma superEnvelope_def (xs : List (List Bool × ℚ)) :
    superEnvelope xs = horizonSuperEnvelope (baseLower xs) (maxLenList (xs.map Prod.fst)) := rfl

/-- Every value `superEnvelope xs σ` is nonnegative. -/
theorem superEnvelope_nonneg (xs : List (List Bool × ℚ)) (σ : List Bool) :
    0 ≤ superEnvelope xs σ := horizonSuperEnvelope_nonneg _ _ σ

/-- The supermartingale envelope of the empty bet list `[]` is identically `0`. -/
@[simp, grind =] lemma superEnvelope_nil (σ : List Bool) : superEnvelope [] σ = 0 := by
  rw [superEnvelope_def, List.map_nil, maxLenList_nil]; cases σ with
  | nil => simp [horizonSuperEnvelope_of_le]
  | cons _ _ => exact horizonSuperEnvelope_of_lt _ (Nat.zero_lt_succ _)

/-- `superEnvelope xs` dominates `baseLower xs` pointwise on `List Bool`. -/
theorem baseLower_le_superEnvelope (xs : List (List Bool × ℚ)) (σ : List Bool) :
    baseLower xs σ ≤ superEnvelope xs σ :=
  le_horizonSuperEnvelope (fun _ h ↦ (baseLower_eq_zero_of_lt_length h).le) σ

/-- Every bet `(σ, q) ∈ xs` is dominated by `superEnvelope xs σ`. -/
theorem le_superEnvelope_of_mem {xs : List (List Bool × ℚ)} {σ : List Bool} {q : ℚ}
    (h : (σ, q) ∈ xs) : q ≤ superEnvelope xs σ :=
  (le_baseLower_of_mem h).trans (baseLower_le_superEnvelope xs σ)

/-- Coercing `superEnvelope xs` to `ℝ` yields a tree supermartingale on `List Bool`. -/
theorem isSupermartingale_superEnvelope (xs : List (List Bool × ℚ)) :
    IsSupermartingale (fun σ ↦ (superEnvelope xs σ : ℝ)) :=
  isSupermartingale_horizonSuperEnvelope _ _

/-- Pointwise bound `(superEnvelope xs σ : ℝ) ≤ d σ` when `d` dominates `baseLower xs`. -/
theorem superEnvelope_le_of_baseLower_le {xs : List (List Bool × ℚ)} {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (hdom : ∀ σ : List Bool, (baseLower xs σ : ℝ) ≤ d σ)
    (σ : List Bool) : (superEnvelope xs σ : ℝ) ≤ d σ :=
  horizonSuperEnvelope_le_of_isSupermartingale hd hdom σ

/-- **Least supermartingale property** over finite bet lists `xs`. -/
theorem superEnvelope_le_of_isSupermartingale {xs : List (List Bool × ℚ)} {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (hdom : ∀ p ∈ xs, (p.2 : ℝ) ≤ d p.1) (σ : List Bool) :
    (superEnvelope xs σ : ℝ) ≤ d σ := by
  refine superEnvelope_le_of_baseLower_le hd (fun τ ↦ ?_) σ
  induction xs with
  | nil => simpa using hd.nonneg τ
  | cons p xs ih =>
    rcases p with ⟨ρ, r⟩; rw [baseLower_cons]; split_ifs with hp
    · subst hp; rw [Rat.cast_max]
      exact max_le (hdom (ρ, r) List.mem_cons_self)
        (ih fun q hq ↦ hdom q (List.mem_cons_of_mem _ hq))
    · exact ih fun q hq ↦ hdom q (List.mem_cons_of_mem _ hq)

/-- Monotonicity of `Computability.superEnvelope` under list inclusion `xs ⊆ ys`. -/
theorem superEnvelope_mono {xs ys : List (List Bool × ℚ)} (hsub : xs ⊆ ys) (σ : List Bool) :
    superEnvelope xs σ ≤ superEnvelope ys σ :=
  (Rat.cast_le (K := ℝ)).mp <| superEnvelope_le_of_isSupermartingale
    (isSupermartingale_superEnvelope ys)
    (fun _ hp ↦ Rat.cast_le.mpr (le_superEnvelope_of_mem (hsub hp))) σ

/-- `Computability.superEnvelope` is computable jointly in `(xs, σ)`. -/
theorem computable_superEnvelope : Computable₂ superEnvelope :=
  computable_horizonSuperEnvelope_of_computable computable_baseLower
    (primrec_maxLenList.comp
      (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂)).to_comp
end BottomUpEnvelope

section EnumCESupermartingale
/-- Primitive-recursive decoding of `m : ℕ` into `(σ, q) : List Bool × ℚ`. -/
def stageBetPair (m : ℕ) : List Bool × ℚ :=
  (binaryWordEquiv m.unpair.1, Denumerable.ofNat ℚ m.unpair.2)

/-- Definitional characterization of `Computability.stageBetPair`. -/
lemma stageBetPair_def (m : ℕ) :
    stageBetPair m = (binaryWordEquiv m.unpair.1, Denumerable.ofNat ℚ m.unpair.2) := rfl

/-- `Computability.stageBetPair` is primitive recursive. -/
theorem primrec_stageBetPair : Primrec stageBetPair :=
  (primrec_binaryWordEquiv.comp (Primrec.fst.comp Primrec.unpair)).pair
    ((Primrec.ofNat ℚ).comp (Primrec.snd.comp Primrec.unpair))

/-- `Computability.stageBetPair` is computable. -/
theorem computable_stageBetPair : Computable stageBetPair := primrec_stageBetPair.to_comp

/-- Every rational bet pair `(σ, q)` is decoded by `stageBetPair` at some `m : ℕ`. -/
theorem stageBetPair_surjective : Function.Surjective stageBetPair := fun ⟨σ, q⟩ ↦
  ⟨Nat.pair (binaryWordEquiv.symm σ) (@Encodable.encode ℚ Primcodable.toEncodable q), by
    rw [stageBetPair_def, Nat.unpair_pair, binaryWordEquiv.apply_symm_apply,
      Denumerable.ofNat_encode]⟩

/-- Stage-$s$ trimmed lower-bound list $T_e(s)$ accepted from Kleene code $c_e$ with root `≤ 1`. -/
def trimmedBetList (e : ℕ) : ℕ → List (List Bool × ℚ)
  | 0 => []
  | s + 1 =>
    let acc := trimmedBetList e s; let p := stageBetPair s.unpair.2
    if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
        superEnvelope (acc ++ [p]) [] ≤ 1 then acc ++ [p] else acc

/-- At stage `0`, the trimmed bet list `trimmedBetList e 0` is empty. -/
@[simp, grind =] lemma trimmedBetList_zero (e : ℕ) : trimmedBetList e 0 = [] := rfl

/-- Recursive stage update of `trimmedBetList e (s + 1)` admitting `stageBetPair s.unpair.2` when
code `e` halts within `s.unpair.1` steps and the resulting root envelope stays at most `1`. -/
lemma trimmedBetList_succ (e s : ℕ) :
    trimmedBetList e (s + 1) =
      if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
          superEnvelope (trimmedBetList e s ++ [stageBetPair s.unpair.2]) [] ≤ 1 then
        trimmedBetList e s ++ [stageBetPair s.unpair.2]
      else trimmedBetList e s := rfl

/-- `Computability.trimmedBetList` is computable jointly in `(e, s)`. -/
theorem computable_trimmedBetList : Computable₂ trimmedBetList := by
  let Q := (ℕ × ℕ) × (ℕ × List (List Bool × ℚ))
  have he : Primrec (fun q : Q ↦ Denumerable.ofNat Nat.Partrec.Code q.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hcand := Computable.list_concat.comp hacc
    (computable_stageBetPair.comp (Computable.snd.comp (Computable.unpair.comp hs.to_comp)))
  have heval := (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair he).pair
      (Primrec.snd.comp (Primrec.unpair.comp hs))))).to_comp
  have hcond := Primrec.and.to_comp.comp heval (computable_ratLeDecide.comp
    ((computable_superEnvelope.comp hcand (Computable.const ([] : List Bool))).pair
      (Computable.const (1 : ℚ))))
  have hstep : Computable₂ (fun (a : ℕ × ℕ) (b : ℕ × List (List Bool × ℚ)) ↦
      cond (((Denumerable.ofNat Nat.Partrec.Code a.1).evaln b.1.unpair.1 b.1.unpair.2).isSome &&
        decide (superEnvelope (b.2 ++ [stageBetPair b.1.unpair.2]) [] ≤ 1))
        (b.2 ++ [stageBetPair b.1.unpair.2]) b.2) :=
    Computable₂.mk <| (Computable.cond hcond hcand hacc).of_eq fun _ ↦ rfl
  refine Computable₂.mk <| (Computable.nat_rec Computable.snd
    (Computable.const ([] : List (List Bool × ℚ))) hstep).of_eq fun ⟨e, s⟩ ↦ ?_
  dsimp only; induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only; rw [ih, trimmedBetList_succ]
    by_cases hc : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome =
        true ∧ superEnvelope (trimmedBetList e s ++ [stageBetPair s.unpair.2]) [] ≤ 1
    · rcases hc with ⟨hb, hr⟩; simp [hb, hr]
    · simp only [hc, ↓reduceIte]
      cases hb : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome
      · rfl
      · simp [show ¬ superEnvelope (trimmedBetList e s ++ [stageBetPair s.unpair.2]) [] ≤ 1 from
          fun hr ↦ hc ⟨hb, hr⟩]

/-- `((e, s), σ) ↦ superEnvelope (trimmedBetList e s) σ` is uniformly computable. -/
theorem computable_superEnvelope_trimmedBetList :
    Computable (fun p : (ℕ × ℕ) × List Bool ↦ superEnvelope (trimmedBetList p.1.1 p.1.2) p.2) :=
  computable_superEnvelope.comp (computable_trimmedBetList.comp
    (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)) Computable.snd

private lemma isPrefix_trimmedBetList_of_le {e s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    trimmedBetList e s₁ <+: trimmedBetList e s₂ := by
  induction h with | refl => exact List.prefix_refl _ | @step _ _ ih =>
    rw [trimmedBetList_succ]; split_ifs; exacts [ih.trans (List.prefix_append _ _), ih]

private lemma exists_dom_of_mem_trimmedBetList {e s : ℕ} {p : List Bool × ℚ}
    (hp : p ∈ trimmedBetList e s) :
    ∃ m : ℕ, stageBetPair m = p ∧ ((Denumerable.ofNat Nat.Partrec.Code e).eval m).Dom := by
  induction s with | zero => simp at hp | succ s ih =>
    rw [trimmedBetList_succ] at hp; split_ifs at hp with hc
    · rcases List.mem_append.mp hp with hm | hm; · exact ih hm
      rw [List.mem_singleton] at hm; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc.1
      exact ⟨s.unpair.2, hm.symm, Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩⟩
    · exact ih hp

/-- For every `e` and `σ`, `s ↦ superEnvelope (trimmedBetList e s) σ` is monotone nondecreasing. -/
theorem monotone_superEnvelope_trimmedBetList (e : ℕ) (σ : List Bool) :
    Monotone (fun s : ℕ ↦ superEnvelope (trimmedBetList e s) σ) :=
  fun _ _ hle ↦ superEnvelope_mono (isPrefix_trimmedBetList_of_le hle).subset σ

/-- At every stage `s`, the root envelope `superEnvelope (trimmedBetList e s) []` is at most `1`. -/
theorem superEnvelope_trimmedBetList_nil_le_one (e s : ℕ) :
    superEnvelope (trimmedBetList e s) [] ≤ 1 := by
  induction s with | zero => simp | succ _ ih =>
    rw [trimmedBetList_succ]; split_ifs with hc; exacts [hc.2, ih]

/-- Real path bound `(superEnvelope (trimmedBetList e s) σ : ℝ) ≤ 2 ^ σ.length` at stage `s`. -/
theorem superEnvelope_trimmedBetList_le_two_pow (e s : ℕ) (σ : List Bool) :
    (superEnvelope (trimmedBetList e s) σ : ℝ) ≤ (2 : ℝ) ^ σ.length := by
  refine ((isSupermartingale_superEnvelope (trimmedBetList e s)).le_two_pow_mul_nil σ).trans ?_
  have hnil : (superEnvelope (trimmedBetList e s) [] : ℝ) ≤ 1 := by
    exact_mod_cast superEnvelope_trimmedBetList_nil_le_one e s
  simpa using mul_le_mul_of_nonneg_left hnil (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ σ.length)

/-- Rational path bound `superEnvelope (trimmedBetList e s) σ ≤ 2 ^ σ.length` at stage `s`. -/
theorem superEnvelope_trimmedBetList_le_two_pow_rat (e s : ℕ) (σ : List Bool) :
    superEnvelope (trimmedBetList e s) σ ≤ (2 : ℚ) ^ σ.length := by
  exact_mod_cast superEnvelope_trimmedBetList_le_two_pow e s σ

/-- Stagewise envelopes of `trimmedBetList e` at `σ` are bounded above in `ℝ` by `2 ^ σ.length`. -/
theorem bddAbove_range_superEnvelope_trimmedBetList (e : ℕ) (σ : List Bool) :
    BddAbove (Set.range (fun s : ℕ ↦ (superEnvelope (trimmedBetList e s) σ : ℝ))) :=
  ⟨(2 : ℝ) ^ σ.length, by rintro _ ⟨s, rfl⟩; exact superEnvelope_trimmedBetList_le_two_pow e s σ⟩

/-- Enumerated left-c.e. supermartingale $d^{(e)}(\sigma) := \sup_s \widehat{t}_{T_e(s)}(\sigma)$
(bounded above by $2^{|\sigma|}$; see `bddAbove_range_superEnvelope_trimmedBetList`). -/
noncomputable def enumCESupermartingale (e : ℕ) (σ : List Bool) : ℝ :=
  ⨆ s : ℕ, (superEnvelope (trimmedBetList e s) σ : ℝ)

/-- Definitional characterization of `Computability.enumCESupermartingale`. -/
lemma enumCESupermartingale_def (e : ℕ) (σ : List Bool) :
    enumCESupermartingale e σ = ⨆ s : ℕ, (superEnvelope (trimmedBetList e s) σ : ℝ) := rfl

/-- Stage bound `(superEnvelope (trimmedBetList e s) σ : ℝ) ≤ enumCESupermartingale e σ`. -/
theorem le_enumCESupermartingale (e s : ℕ) (σ : List Bool) :
    (superEnvelope (trimmedBetList e s) σ : ℝ) ≤ enumCESupermartingale e σ :=
  le_ciSup (bddAbove_range_superEnvelope_trimmedBetList e σ) s

/-- Every value `enumCESupermartingale e σ` is nonnegative. -/
theorem enumCESupermartingale_nonneg (e : ℕ) (σ : List Bool) : 0 ≤ enumCESupermartingale e σ := by
  simpa using le_enumCESupermartingale e 0 σ

/-- Every enumerated supermartingale satisfies `enumCESupermartingale e σ ≤ 2 ^ σ.length`. -/
theorem enumCESupermartingale_le_two_pow (e : ℕ) (σ : List Bool) :
    enumCESupermartingale e σ ≤ (2 : ℝ) ^ σ.length :=
  ciSup_le fun s ↦ superEnvelope_trimmedBetList_le_two_pow e s σ

/-- At `[]`, `enumCESupermartingale e [] ≤ 1` for every `e : ℕ`. -/
theorem enumCESupermartingale_nil_le_one (e : ℕ) : enumCESupermartingale e [] ≤ 1 :=
  ciSup_le fun s ↦ by exact_mod_cast superEnvelope_trimmedBetList_nil_le_one e s

/-- `(superEnvelope (trimmedBetList e s) σ : ℝ)` converges to `enumCESupermartingale e σ`. -/
theorem tendsto_superEnvelope_trimmedBetList (e : ℕ) (σ : List Bool) :
    Filter.Tendsto (fun s : ℕ ↦ (superEnvelope (trimmedBetList e s) σ : ℝ))
      Filter.atTop (nhds (enumCESupermartingale e σ)) :=
  tendsto_atTop_ciSup
    (fun _ _ hle ↦ Rat.cast_le.mpr (monotone_superEnvelope_trimmedBetList e σ hle))
    (bddAbove_range_superEnvelope_trimmedBetList e σ)

/-- For every index `e : ℕ`, `enumCESupermartingale e` is a left-c.e. supermartingale. -/
theorem isCESupermartingale_enumCESupermartingale (e : ℕ) :
    IsCESupermartingale (enumCESupermartingale e) := by
  refine isCESupermartingale_iff.mpr ⟨isSupermartingale_iff.mpr
    ⟨enumCESupermartingale_nonneg e, fun σ ↦ le_of_tendsto_of_tendsto
      ((tendsto_superEnvelope_trimmedBetList e (σ ++ [false])).add
        (tendsto_superEnvelope_trimmedBetList e (σ ++ [true])))
      ((tendsto_superEnvelope_trimmedBetList e σ).const_mul 2)
      (Filter.Eventually.of_forall fun s ↦
        (isSupermartingale_superEnvelope (trimmedBetList e s)).step_le σ)⟩, ?_⟩
  let g : ℕ → List Bool → ℚ := fun s σ ↦ superEnvelope (trimmedBetList e s) σ
  have hg : Computable₂ g := Computable₂.mk <| (computable_superEnvelope_trimmedBetList.comp
    (((Computable.const e).pair Computable.fst).pair Computable.snd)).of_eq fun _ ↦ rfl
  exact isLeftCE_of_tendsto_computable_rat g hg (monotone_superEnvelope_trimmedBetList e)
    (tendsto_superEnvelope_trimmedBetList e)

/-- **Universal enumeration**: every left-c.e. supermartingale `d` with `d [] ≤ 1` equals
`enumCESupermartingale e` for some `e : ℕ`. -/
theorem exists_enumCESupermartingale_eq_of_nil_le_one {d : List Bool → ℝ}
    (hd : IsCESupermartingale d) (hnil : d [] ≤ 1) :
    ∃ e : ℕ, ∀ σ : List Bool, enumCESupermartingale e σ = d σ := by
  let P : ℕ → Prop := fun m ↦ ((stageBetPair m).2 : ℝ) < d (stageBetPair m).1
  have hP : REPred P := Partrec.comp (isLeftCE_iff.mp hd.isLeftCE) computable_stageBetPair
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hP
  let e := Encodable.encode c
  have hce : Denumerable.ofNat Nat.Partrec.Code e = c := Denumerable.ofNat_encode c
  have hsound : ∀ (s : ℕ), ∀ p ∈ trimmedBetList e s, (p.2 : ℝ) ≤ d p.1 := fun s p hp ↦ by
    obtain ⟨m, rfl, hdom⟩ := exists_dom_of_mem_trimmedBetList hp
    rw [hce, ← hc m] at hdom; exact hdom.le
  refine ⟨e, fun σ ↦ le_antisymm ?_ ?_⟩
  · exact ciSup_le fun s ↦ superEnvelope_le_of_isSupermartingale hd.isSupermartingale (hsound s) σ
  · by_contra! hlt
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt; obtain ⟨m, hm⟩ := stageBetPair_surjective (σ, q)
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc m).mp (by simp only [P, hm]; exact hq₂))
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    let s := Nat.pair k m
    have heval : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome =
        true := by rw [hce, Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, hk⟩
    have hcand_dom :
        ∀ p ∈ trimmedBetList e s ++ [stageBetPair s.unpair.2], (p.2 : ℝ) ≤ d p.1 := fun p hp ↦ by
      rcases List.mem_append.mp hp with hmem | hmem
      · exact hsound s p hmem
      · rw [List.mem_singleton, Nat.unpair_pair, hm] at hmem; subst hmem; exact hq₂.le
    have htrim : superEnvelope (trimmedBetList e s ++ [stageBetPair s.unpair.2]) [] ≤ 1 :=
      (Rat.cast_le (K := ℝ)).mp ((superEnvelope_le_of_isSupermartingale
        hd.isSupermartingale hcand_dom []).trans (by simpa using hnil))
    have hmem_succ : (σ, q) ∈ trimmedBetList e (s + 1) := by
      rw [trimmedBetList_succ]; split_ifs with hcond
      · rw [Nat.unpair_pair, hm]; exact List.mem_append_right _ (List.mem_singleton_self (σ, q))
      · exact False.elim (hcond ⟨heval, htrim⟩)
    exact hq₁.not_ge ((Rat.cast_le.mpr (le_superEnvelope_of_mem hmem_succ)).trans
      (le_enumCESupermartingale e (s + 1) σ))
end EnumCESupermartingale

section OptimalCESupermartingale
/-- Levin's optimal left-c.e. supermartingale $d_{\mathrm{univ}}(\sigma)$ (summable for every `σ`;
see `summable_optimalCESupermartingale`). -/
noncomputable def optimalCESupermartingale (σ : List Bool) : ℝ :=
  ∑' e : ℕ, (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ

/-- Definitional characterization of `Computability.optimalCESupermartingale`. -/
lemma optimalCESupermartingale_def (σ : List Bool) :
    optimalCESupermartingale σ = ∑' e : ℕ, (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ := rfl

private lemma summable_half_pow_succ : Summable (fun e : ℕ ↦ (2 : ℝ)⁻¹ ^ (e + 1)) :=
  (summable_geometric_two.mul_left (2 : ℝ)⁻¹).congr fun e ↦ by rw [pow_succ', one_div]

/-- For every `σ : List Bool`, the series defining `optimalCESupermartingale σ` is summable. -/
theorem summable_optimalCESupermartingale (σ : List Bool) :
    Summable (fun e : ℕ ↦ (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ) := by
  have hroot := Summable.of_nonneg_of_le
    (fun e ↦ mul_nonneg (by positivity) (enumCESupermartingale_nonneg e []))
    (fun e ↦ mul_le_of_le_one_right (by positivity) (enumCESupermartingale_nil_le_one e))
    summable_half_pow_succ
  exact summable_apply_of_isSupermartingale
    (fun e ↦ (isCESupermartingale_enumCESupermartingale e).isSupermartingale.smul_of_nonneg
      (by positivity)) hroot σ

private def optimalStageSum (s : ℕ) (σ : List Bool) : ℕ → ℚ
  | 0 => 0
  | e + 1 => optimalStageSum s σ e + (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e s) σ

private lemma optimalStageSum_eq_sum (s : ℕ) (σ : List Bool) :
    ∀ k : ℕ, optimalStageSum s σ k =
      ∑ e ∈ Finset.range k, (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e s) σ
  | 0 => by simp [optimalStageSum]
  | k + 1 => by rw [optimalStageSum, optimalStageSum_eq_sum s σ k, Finset.sum_range_succ]

private lemma computable_optimalStageSum :
    Computable₂ (fun s σ ↦ optimalStageSum s σ s) := by
  have hterm : Computable₂ (fun (p : ℕ × List Bool) (eq : ℕ × ℚ) ↦
      eq.2 + (2 : ℚ)⁻¹ ^ (eq.1 + 1) * superEnvelope (trimmedBetList eq.1 p.1) p.2) :=
    Computable₂.mk <| (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (computable_rat_mul.comp (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp)
        (computable_superEnvelope_trimmedBetList.comp
          (((Computable.fst.comp Computable.snd).pair (Computable.fst.comp Computable.fst)).pair
            (Computable.snd.comp Computable.fst))))).of_eq fun _ ↦ rfl
  refine Computable₂.mk <| (Computable.nat_rec (α := ℕ × List Bool) Computable.fst
    (Computable.const (0 : ℚ)) hterm).of_eq fun ⟨s, σ⟩ ↦ ?_
  suffices ∀ k : ℕ, Nat.rec (0 : ℚ)
      (fun e acc ↦ acc + (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e s) σ) k =
    optimalStageSum s σ k from this s
  intro k; induction k with | zero => rfl | succ _ ih => dsimp only [optimalStageSum]; rw [ih]

/-- `Computability.optimalCESupermartingale` is a left-c.e. supermartingale. -/
theorem isCESupermartingale_optimalCESupermartingale :
    IsCESupermartingale optimalCESupermartingale := by
  refine isCESupermartingale_iff.mpr ⟨isSupermartingale_tsum
    (fun e ↦ (isCESupermartingale_enumCESupermartingale e).isSupermartingale.smul_of_nonneg
      (by positivity)) (summable_optimalCESupermartingale []), ?_⟩
  have hnn (e s : ℕ) (σ : List Bool) :
      0 ≤ (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e s) σ :=
    mul_nonneg (by positivity) (superEnvelope_nonneg _ σ)
  have hmono : ∀ σ : List Bool, Monotone (fun s ↦ optimalStageSum s σ s) := fun σ s₁ s₂ hle ↦ by
    dsimp only; rw [optimalStageSum_eq_sum, optimalStageSum_eq_sum]
    exact (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      (monotone_superEnvelope_trimmedBetList e σ hle) (by positivity)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun e _ _ ↦ hnn e s₂ σ)
  refine isLeftCE_of_tendsto_computable_rat _ computable_optimalStageSum hmono fun σ ↦ ?_
  have hsum_range : ∀ k : ℕ, Filter.Tendsto (fun s : ℕ ↦ ∑ e ∈ Finset.range k,
      (((2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e s) σ : ℚ) : ℝ)) Filter.atTop
      (nhds (∑ e ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((tendsto_superEnvelope_trimmedBetList k σ).const_mul
        ((2 : ℝ)⁻¹ ^ (k + 1))).congr fun s ↦ by push_cast; rfl)
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · rw [optimalCESupermartingale_def] at hl
    obtain ⟨N, hN⟩ := (((summable_optimalCESupermartingale σ).hasSum.tendsto_sum_nat).eventually
      (Ioi_mem_nhds hl)).exists
    filter_upwards [(hsum_range N).eventually (Ioi_mem_nhds hN), Filter.eventually_ge_atTop N]
      with s hs hNs
    rw [optimalStageSum_eq_sum, Rat.cast_sum]
    exact hs.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNs)
      fun e _ _ ↦ Rat.cast_nonneg.mpr (hnn e s σ))
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [optimalStageSum_eq_sum, Rat.cast_sum]
    refine ((Finset.sum_le_sum fun e _ ↦ ?_).trans
      (optimalCESupermartingale_def σ ▸ (summable_optimalCESupermartingale σ).sum_le_tsum
        (Finset.range s) fun e _ ↦ mul_nonneg (by positivity)
          (enumCESupermartingale_nonneg e σ))).trans_lt hu
    push_cast; exact mul_le_mul_of_nonneg_left (le_enumCESupermartingale e s σ) (by positivity)

/-- Every value `optimalCESupermartingale σ` is nonnegative. -/
theorem optimalCESupermartingale_nonneg (σ : List Bool) : 0 ≤ optimalCESupermartingale σ :=
  isCESupermartingale_optimalCESupermartingale.isSupermartingale.nonneg σ

/-- The initial capital `optimalCESupermartingale []` is at most `1`. -/
theorem optimalCESupermartingale_nil_le_one : optimalCESupermartingale [] ≤ 1 := by
  rw [optimalCESupermartingale_def]
  calc (∑' e : ℕ, (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e [])
      ≤ ∑' e : ℕ, (2 : ℝ)⁻¹ ^ (e + 1) := (summable_optimalCESupermartingale []).tsum_le_tsum
          (fun e ↦ mul_le_of_le_one_right (by positivity) (enumCESupermartingale_nil_le_one e))
          summable_half_pow_succ
    _ = ∑' e : ℕ, (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ e := by congr 1; ext e; rw [pow_succ', one_div]
    _ = (2 : ℝ)⁻¹ * ∑' e : ℕ, (1 / 2 : ℝ) ^ e := tsum_mul_left
    _ = 1 := by rw [tsum_geometric_two]; norm_num

/-- **Levin's optimal left-c.e. supermartingale theorem (multiplicative universality)**. -/
theorem exists_pos_mul_le_optimalCESupermartingale {d : List Bool → ℝ}
    (hd : IsCESupermartingale d) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ : List Bool, c * d σ ≤ optimalCESupermartingale σ := by
  let q₀ : ℚ := ((⌈d []⌉₊ + 1 : ℕ) : ℚ)⁻¹; have hq₀ : 0 < q₀ := by positivity
  have hnil : (q₀ : ℝ) * d [] ≤ 1 := by
    dsimp only [q₀]; push_cast; rw [inv_mul_le_iff₀ (by positivity)]; linarith [Nat.le_ceil (d [])]
  obtain ⟨e, he⟩ := exists_enumCESupermartingale_eq_of_nil_le_one (hd.rat_mul_of_pos hq₀) hnil
  refine ⟨(2 : ℝ)⁻¹ ^ (e + 1) * (q₀ : ℝ), mul_pos (by positivity) (Rat.cast_pos.mpr hq₀),
    fun σ ↦ ?_⟩
  calc ((2 : ℝ)⁻¹ ^ (e + 1) * (q₀ : ℝ)) * d σ
      = (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ := by rw [mul_assoc, ← he σ]
    _ ≤ optimalCESupermartingale σ := by
        rw [optimalCESupermartingale_def]
        simpa using (summable_optimalCESupermartingale σ).sum_le_tsum {e}
          fun i _ ↦ mul_nonneg (by positivity) (enumCESupermartingale_nonneg i σ)

/-- The initial capital `optimalCESupermartingale []` is strictly positive. -/
theorem optimalCESupermartingale_nil_pos : 0 < optimalCESupermartingale [] := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_optimalCESupermartingale
    (isCEMartingale_ratCast_of_nonneg (q := 1) zero_le_one).isCESupermartingale
  exact lt_of_lt_of_le (by simpa using hc) (hle [])

/-- **Optimal Supermartingale Randomness Characterization**: `X : ℕ → Bool` is Martin-Löf random if
and only if `optimalCESupermartingale` does not succeed on `X`. -/
@[grind =] theorem isMartinLofRandom_iff_not_succeedsOn_optimalCESupermartingale {X : ℕ → Bool} :
    IsMartinLofRandom X ↔ ¬ SucceedsOn optimalCESupermartingale X := by
  refine ⟨fun hX ↦ hX.not_succeedsOn isCESupermartingale_optimalCESupermartingale,
    fun hnot ↦ isMartinLofRandom_iff_forall_isCESupermartingale.mpr fun d hd hsuc ↦ ?_⟩
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_optimalCESupermartingale hd
  exact hnot (hsuc.mono_const_mul hc hle)

/-- `optimalCESupermartingale` succeeds on `X` if and only if `X` is not Martin-Löf random. -/
theorem succeedsOn_optimalCESupermartingale_iff_not_isMartinLofRandom {X : ℕ → Bool} :
    SucceedsOn optimalCESupermartingale X ↔ ¬ IsMartinLofRandom X := by
  rw [isMartinLofRandom_iff_not_succeedsOn_optimalCESupermartingale, not_not]

/-- `optimalCESupermartingale` succeeds on every non-Martin-Löf-random sequence `X : ℕ → Bool`. -/
theorem succeedsOn_optimalCESupermartingale_of_not_isMartinLofRandom {X : ℕ → Bool}
    (hX : ¬ IsMartinLofRandom X) : SucceedsOn optimalCESupermartingale X :=
  succeedsOn_optimalCESupermartingale_iff_not_isMartinLofRandom.mpr hX

/-- `optimalCESupermartingale` succeeds on the constant-`false` sequence `fun _ ↦ false`. -/
theorem succeedsOn_optimalCESupermartingale_const_false :
    SucceedsOn optimalCESupermartingale (fun _ ↦ false) :=
  succeedsOn_optimalCESupermartingale_of_not_isMartinLofRandom
    (not_isMartinLofRandom_of_computable (Computable.const false))

/-- Active witness: there exists a sequence `X : ℕ → Bool` on which `optimalCESupermartingale`
succeeds. -/
theorem exists_succeedsOn_optimalCESupermartingale :
    ∃ X : ℕ → Bool, SucceedsOn optimalCESupermartingale X :=
  ⟨fun _ ↦ false, succeedsOn_optimalCESupermartingale_const_false⟩

/-- Non-tautology witness: there exists a sequence `X : ℕ → Bool` on which
`optimalCESupermartingale` does not succeed. -/
theorem exists_not_succeedsOn_optimalCESupermartingale :
    ∃ X : ℕ → Bool, ¬ SucceedsOn optimalCESupermartingale X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom
  ⟨X, isMartinLofRandom_iff_not_succeedsOn_optimalCESupermartingale.mp hX⟩
end OptimalCESupermartingale

end Computability
