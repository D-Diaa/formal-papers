module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Kleene Quantifier Functionals, Kohlenbach's Discontinuity Reduction, and the Suslin Functional

This module formalizes the foundational higher-order quantifier functionals of Reverse Mathematics
over finite types ($\mathcal{L}_\omega$):
- canonical finite-sequence prefix encodings `encodeNatPrefix` ($\overline{g}n$) on Baire space
  $\mathbb{N} \to \mathbb{N}$, together with decoding, length-$0$ normalization, two-length
  injectivity, and positivity of non-empty prefix codes;
- Kleene's second-order existential quantifier functional `IsKleeneExists2` ($\exists^2$), its
  canonical classical realization `kleeneExists2`, uniqueness, indicator-sequence evaluations, and
  topological discontinuity on Baire space at the constant-$1$ sequence;
- Kohlenbach's freezing sequence `kohlenbachSeq`, limit point `kohlenbachPoint`, explicit
  reduction `kohlenbachExists2FromDiscontinuous` reconstructing $(\exists^2)$ from any
  discontinuous real function $F : \mathbb{R} \to \mathbb{R}$, and a concrete right-step function
  witness on $\mathbb{R}$;
- the Suslin functional `IsSuslinFunctional` ($\mathcal{S}^2$), Kleene's third-order quantifier
  functional `IsKleeneExists3` ($\exists^3$), their canonical classical witnesses
  `suslinFunctional` and `kleeneExists3`, discontinuity of $(\mathcal{S}^2)$ on Baire space, and
  their relative definability hierarchy $(\exists^2) \le (\mathcal{S}^2) \le (\exists^3)$.

## Main declarations

- `encodeNatPrefix`, `encodeNatPrefix_def`, `encodeNatPrefix_zero`, `ofNat_encodeNatPrefix`,
  `decode_encodeNatPrefix`, `encodeNatPrefix_eq_encodeNatPrefix_iff`, `encodeNatPrefix_eq_iff`,
  `encodeNatPrefix_injective_right`, `encodeNatPrefix_ne_zero_of_pos`: canonical finite-sequence
  prefix code $\overline{g}n$.
- `IsKleeneExists2`, `isKleeneExists2_iff`, `kleeneExists2`, `kleeneExists2_def`,
  `isKleeneExists2_kleeneExists2`, `kleeneExists2_le_one`, `kleeneExists2_eq_zero_iff`,
  `kleeneExists2_eq_one_iff`, `IsKleeneExists2.eq_kleeneExists2`, `exists_isKleeneExists2`,
  `exists_not_isKleeneExists2`, `IsKleeneExists2.apply_ite_eq_zero_iff`,
  `IsKleeneExists2.apply_ite_one_zero_eq_zero_iff`: Kleene's second-order quantifier $(\exists^2)$.
- `IsKleeneExists2.not_continuousAt_const_one`, `IsKleeneExists2.not_continuous`: discontinuity of
  $(\exists^2)$ on Baire space.
- `kohlenbachSeq`, `kohlenbachSeq_def`, `kohlenbachPoint`, `kohlenbachPoint_def`,
  `kohlenbachPoint_of_exists`, `kohlenbachPoint_of_forall_ne_zero`, `kohlenbachSeq_of_exists`,
  `kohlenbachSeq_of_forall_ne_zero`, `tendsto_kohlenbachSeq`,
  `kohlenbachExists2FromDiscontinuous`, `kohlenbachExists2FromDiscontinuous_def`,
  `kohlenbachExists2FromDiscontinuous_apply`, `kohlenbachExists2FromDiscontinuous_eq_zero_iff`,
  `kohlenbachExists2FromDiscontinuous_eq_one_iff`,
  `isKleeneExists2_kohlenbachExists2FromDiscontinuous`,
  `exists_kleeneExists2_of_seq_discontinuous`,
  `exists_kohlenbachExists2FromDiscontinuous_of_not_continuousAt`,
  `exists_kohlenbachExists2FromDiscontinuous_of_not_continuous`,
  `kohlenbachExists2FromDiscontinuous_ite_pos_witness`: Kohlenbach's reduction of $(\exists^2)$ to
  any discontinuous real function and its concrete step-function witness.
- `IsSuslinFunctional`, `isSuslinFunctional_iff`, `suslinFunctional`, `suslinFunctional_def`,
  `isSuslinFunctional_suslinFunctional`, `suslinFunctional_le_one`, `suslinFunctional_eq_zero_iff`,
  `suslinFunctional_eq_one_iff`, `IsSuslinFunctional.eq_suslinFunctional`,
  `exists_isSuslinFunctional`, `exists_not_isSuslinFunctional`, `suslinToKleeneAux`,
  `suslinToKleeneAux_def`, `suslinToKleeneAux_zero`, `suslinToKleeneAux_encodeNatPrefix_one`,
  `suslinToKleeneAux_encodeNatPrefix_ne_one`, `IsSuslinFunctional.isKleeneExists2_comp`,
  `continuous_suslinToKleeneAux`, `IsSuslinFunctional.not_continuous`: the Suslin functional
  $(\mathcal{S}^2)$, its reduction to $(\exists^2)$, and its discontinuity on Baire space.
- `IsKleeneExists3`, `isKleeneExists3_iff`, `kleeneExists3`, `kleeneExists3_def`,
  `isKleeneExists3_kleeneExists3`, `kleeneExists3_le_one`, `kleeneExists3_eq_zero_iff`,
  `kleeneExists3_eq_one_iff`, `IsKleeneExists3.eq_kleeneExists3`, `exists_isKleeneExists3`,
  `exists_not_isKleeneExists3`, `IsKleeneExists3.isKleeneExists2_comp`,
  `IsKleeneExists3.isSuslinFunctional_comp`: Kleene's third-order quantifier $(\exists^3)$ and its
  reductions to $(\exists^2)$ and $(\mathcal{S}^2)$.
-/

@[expose] public section


section PrefixEncoding

/-- The canonical finite-sequence prefix code $\overline{g}n \in \mathbb{N}$ of the first $n$
values $\langle g(0), \dots, g(n - 1) \rangle$ of a sequence $g : \mathbb{N} \to \mathbb{N}$. -/
def encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun i : Fin n ↦ g i))

/-- Definitional expansion of `encodeNatPrefix` via `Encodable.encode` and `List.ofFn`. -/
lemma encodeNatPrefix_def (g : ℕ → ℕ) (n : ℕ) :
    encodeNatPrefix g n = Encodable.encode (List.ofFn (fun i : Fin n ↦ g i)) :=
  rfl

/-- The prefix code of length $0$ of any sequence $g : \mathbb{N} \to \mathbb{N}$ is $0$. -/
@[simp, grind =]
lemma encodeNatPrefix_zero (g : ℕ → ℕ) :
    encodeNatPrefix g 0 = 0 :=
  rfl

/-- Decoding `encodeNatPrefix` of $(g, n)$ via `Denumerable.ofNat` recovers `List.ofFn` on
$i \mapsto g(i)$ over $\mathrm{Fin}\;n$. -/
@[simp, grind =]
lemma ofNat_encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) :
    Denumerable.ofNat (List ℕ) (encodeNatPrefix g n) = List.ofFn (fun i : Fin n ↦ g i) :=
  Denumerable.ofNat_encode _

/-- Decoding `encodeNatPrefix` of $(g, n)$ via `Encodable.decode` on $\mathrm{List}\;\mathbb{N}$
recovers `List.ofFn` on $i \mapsto g(i)$ over $\mathrm{Fin}\;n$. -/
@[grind =]
lemma decode_encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) :
    Encodable.decode (α := List ℕ) (encodeNatPrefix g n) =
      some (List.ofFn (fun i : Fin n ↦ g i)) :=
  Encodable.encodek _

/-- Two prefix codes given by `encodeNatPrefix` at $(g_1, n_1)$ and $(g_2, n_2)$ are equal if and
only if $n_1 = n_2$ and $g_1(i) = g_2(i)$ for all $i < n_1$. -/
@[simp, grind =]
lemma encodeNatPrefix_eq_encodeNatPrefix_iff {g₁ g₂ : ℕ → ℕ} {n₁ n₂ : ℕ} :
    encodeNatPrefix g₁ n₁ = encodeNatPrefix g₂ n₂ ↔ n₁ = n₂ ∧ ∀ i < n₁, g₁ i = g₂ i := by
  constructor
  · intro h
    have hlist : List.ofFn (fun i : Fin n₁ ↦ g₁ i) = List.ofFn (fun i : Fin n₂ ↦ g₂ i) :=
      Encodable.encode_injective h
    have hn : n₁ = n₂ := by simpa using congr_arg List.length hlist
    subst hn
    exact ⟨rfl, Fin.forall_iff.mp (funext_iff.mp (List.ofFn_inj.mp hlist))⟩
  · rintro ⟨rfl, h⟩
    simpa only [encodeNatPrefix_def, Encodable.encode_inj, List.ofFn_inj, funext_iff,
      Fin.forall_iff] using h

/-- Two sequences $g_1, g_2 : \mathbb{N} \to \mathbb{N}$ have the same prefix code of length $n$
if and only if they agree on all indices $i < n$. -/
@[grind =]
lemma encodeNatPrefix_eq_iff {g₁ g₂ : ℕ → ℕ} {n : ℕ} :
    encodeNatPrefix g₁ n = encodeNatPrefix g₂ n ↔ ∀ i < n, g₁ i = g₂ i := by
  simp only [encodeNatPrefix_eq_encodeNatPrefix_iff, true_and]

/-- For any sequence $g : \mathbb{N} \to \mathbb{N}$, `encodeNatPrefix` at $g$ is injective in the
prefix length $n$. -/
lemma encodeNatPrefix_injective_right (g : ℕ → ℕ) : Function.Injective (encodeNatPrefix g) :=
  fun _ _ hmn ↦ (encodeNatPrefix_eq_encodeNatPrefix_iff.mp hmn).1

/-- For any sequence $g : \mathbb{N} \to \mathbb{N}$ and positive length $n > 0$, `encodeNatPrefix`
at $(g, n)$ is nonzero. -/
lemma encodeNatPrefix_ne_zero_of_pos (g : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    encodeNatPrefix g n ≠ 0 :=
  fun h ↦ hn.ne' (encodeNatPrefix_injective_right g (h.trans (encodeNatPrefix_zero g).symm))

end PrefixEncoding


section KleeneExists2

private lemma eq_one_iff_of_le_one_of_eq_zero_iff {a : ℕ} {P : Prop} (hle : a ≤ 1)
    (hz : a = 0 ↔ P) : a = 1 ↔ ¬ P :=
  (by omega : a = 1 ↔ a ≠ 0).trans hz.not

/-- A type-2 functional $E : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is a witness for Kleene's
existential quantifier $(\exists^2)$ if $E(f) \le 1$ and $E(f) = 0 \iff \exists n,\; f(n) = 0$ for
all $f : \mathbb{N} \to \mathbb{N}$. -/
def IsKleeneExists2 (E : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ f : ℕ → ℕ, E f ≤ 1) ∧ ∀ f : ℕ → ℕ, (E f = 0 ↔ ∃ n : ℕ, f n = 0)

/-- Definitional characterization of `IsKleeneExists2`. -/
@[simp, grind =]
lemma isKleeneExists2_iff {E : (ℕ → ℕ) → ℕ} :
    IsKleeneExists2 E ↔
      (∀ f : ℕ → ℕ, E f ≤ 1) ∧ ∀ f : ℕ → ℕ, (E f = 0 ↔ ∃ n : ℕ, f n = 0) :=
  Iff.rfl

/-- Any functional $E$ satisfying `IsKleeneExists2` is bounded above by $1$ on every sequence
$f : \mathbb{N} \to \mathbb{N}$. -/
lemma IsKleeneExists2.apply_le_one {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E) (f : ℕ → ℕ) :
    E f ≤ 1 :=
  hE.1 f

/-- For any functional $E$ satisfying `IsKleeneExists2` and any sequence
$f : \mathbb{N} \to \mathbb{N}$, $E(f) = 0$ holds if and only if
$\exists n : \mathbb{N},\; f(n) = 0$. -/
lemma IsKleeneExists2.apply_eq_zero_iff {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E) (f : ℕ → ℕ) :
    E f = 0 ↔ ∃ n : ℕ, f n = 0 :=
  hE.2 f

/-- For any functional $E$ satisfying `IsKleeneExists2` and any sequence
$f : \mathbb{N} \to \mathbb{N}$, $E(f) = 1$ holds if and only if
$\forall n : \mathbb{N},\; f(n) \ne 0$. -/
lemma IsKleeneExists2.apply_eq_one_iff {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E) (f : ℕ → ℕ) :
    E f = 1 ↔ ∀ n : ℕ, f n ≠ 0 :=
  (eq_one_iff_of_le_one_of_eq_zero_iff (hE.apply_le_one f) (hE.apply_eq_zero_iff f)).trans
    not_exists

/-- The canonical classical witness for Kleene's quantifier $(\exists^2)$, sending $f$ to $0$ if
$\exists n : \mathbb{N},\; f(n) = 0$ and to $1$ otherwise. -/
noncomputable def kleeneExists2 (f : ℕ → ℕ) : ℕ := by
  classical exact if ∃ n : ℕ, f n = 0 then 0 else 1

/-- Definitional expansion of `kleeneExists2` on a sequence $f : \mathbb{N} \to \mathbb{N}$. -/
lemma kleeneExists2_def (f : ℕ → ℕ) :
    kleeneExists2 f = @ite ℕ (∃ n : ℕ, f n = 0) (Classical.propDecidable _) 0 1 :=
  rfl

/-- The canonical functional `kleeneExists2` satisfies `IsKleeneExists2`. -/
lemma isKleeneExists2_kleeneExists2 : IsKleeneExists2 kleeneExists2 := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [kleeneExists2_def]
    split_ifs <;> omega
  · rw [kleeneExists2_def]
    split_ifs with h <;> simp [h]

/-- For every sequence $f : \mathbb{N} \to \mathbb{N}$, `kleeneExists2` at $f$ is at most $1$. -/
lemma kleeneExists2_le_one (f : ℕ → ℕ) : kleeneExists2 f ≤ 1 :=
  isKleeneExists2_kleeneExists2.apply_le_one f

/-- For every sequence $f : \mathbb{N} \to \mathbb{N}$, `kleeneExists2` at $f$ equals $0$ if and
only if $\exists n : \mathbb{N},\; f(n) = 0$. -/
@[simp, grind =]
lemma kleeneExists2_eq_zero_iff (f : ℕ → ℕ) :
    kleeneExists2 f = 0 ↔ ∃ n : ℕ, f n = 0 :=
  isKleeneExists2_kleeneExists2.apply_eq_zero_iff f

/-- For every sequence $f : \mathbb{N} \to \mathbb{N}$, `kleeneExists2` at $f$ equals $1$ if and
only if $\forall n : \mathbb{N},\; f(n) \ne 0$. -/
@[simp, grind =]
lemma kleeneExists2_eq_one_iff (f : ℕ → ℕ) :
    kleeneExists2 f = 1 ↔ ∀ n : ℕ, f n ≠ 0 :=
  isKleeneExists2_kleeneExists2.apply_eq_one_iff f

/-- Any functional satisfying `IsKleeneExists2` is equal to `kleeneExists2`. -/
lemma IsKleeneExists2.eq_kleeneExists2 {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E) :
    E = kleeneExists2 := by
  funext f
  by_cases h : ∃ n : ℕ, f n = 0
  · rw [(hE.apply_eq_zero_iff f).2 h, (kleeneExists2_eq_zero_iff f).2 h]
  · push Not at h
    rw [(hE.apply_eq_one_iff f).2 h, (kleeneExists2_eq_one_iff f).2 h]

/-- There exists a type-2 functional satisfying `IsKleeneExists2`. -/
lemma exists_isKleeneExists2 : ∃ E : (ℕ → ℕ) → ℕ, IsKleeneExists2 E :=
  ⟨kleeneExists2, isKleeneExists2_kleeneExists2⟩

/-- There exists a type-2 functional that does not satisfy `IsKleeneExists2`. -/
lemma exists_not_isKleeneExists2 : ∃ E : (ℕ → ℕ) → ℕ, ¬ IsKleeneExists2 E := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h1 := (h.apply_eq_one_iff (fun _ ↦ 1)).2 (fun _ ↦ one_ne_zero)
  exact zero_ne_one h1

/-- If $E$ satisfies `IsKleeneExists2`, then $E(\lambda n.\; \text{if } P(n) \text{ then } 0
\text{ else } 1) = 0 \iff \exists n,\; P(n)$. -/
lemma IsKleeneExists2.apply_ite_eq_zero_iff {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E)
    (P : ℕ → Prop) [DecidablePred P] :
    E (fun n ↦ if P n then 0 else 1) = 0 ↔ ∃ n : ℕ, P n := by
  rw [hE.apply_eq_zero_iff]
  exact exists_congr fun n ↦ by split_ifs with h <;> simp [h]

/-- If $E$ satisfies `IsKleeneExists2`, then $E(\lambda n.\; \text{if } P(n) \text{ then } 1
\text{ else } 0) = 0 \iff \exists n,\; \neg P(n)$. -/
lemma IsKleeneExists2.apply_ite_one_zero_eq_zero_iff {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E)
    (P : ℕ → Prop) [DecidablePred P] :
    E (fun n ↦ if P n then 1 else 0) = 0 ↔ ∃ n : ℕ, ¬ P n := by
  rw [hE.apply_eq_zero_iff]
  exact exists_congr fun n ↦ by split_ifs with h <;> simp [h]

/-- Any functional $E$ satisfying `IsKleeneExists2` is discontinuous on Baire space
$\mathbb{N} \to \mathbb{N}$ at the constant-$1$ sequence. -/
theorem IsKleeneExists2.not_continuousAt_const_one {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E) :
    ¬ ContinuousAt E (fun _ : ℕ ↦ 1) := by
  intro hcont
  let u : ℕ → ℕ → ℕ := fun k n ↦ if n = k then 0 else 1
  have hu : Filter.Tendsto u Filter.atTop (nhds (fun _ : ℕ ↦ 1)) := by
    rw [tendsto_pi_nhds]
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with k hk
    exact (ite_eq_right_iff.2 (fun hnk ↦ absurd hnk (ne_of_lt hk))).symm
  have hE0 : ∀ k : ℕ, E (u k) = 0 :=
    fun k ↦ (hE.apply_eq_zero_iff (u k)).2 ⟨k, by simp [u]⟩
  have hE1 : E (fun _ : ℕ ↦ 1) = 1 :=
    (hE.apply_eq_one_iff (fun _ : ℕ ↦ 1)).2 (fun _ ↦ one_ne_zero)
  have hlim1 : Filter.Tendsto (E ∘ u) Filter.atTop (nhds 1) :=
    hE1 ▸ hcont.tendsto.comp hu
  have hlim0 : Filter.Tendsto (E ∘ u) Filter.atTop (nhds 0) := by
    have hcomp : E ∘ u = fun _ : ℕ ↦ 0 := funext hE0
    rw [hcomp]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- Any functional $E$ satisfying `IsKleeneExists2` is discontinuous on Baire space
$\mathbb{N} \to \mathbb{N}$. -/
theorem IsKleeneExists2.not_continuous {E : (ℕ → ℕ) → ℕ} (hE : IsKleeneExists2 E) :
    ¬ Continuous E :=
  fun hcont ↦ hE.not_continuousAt_const_one hcont.continuousAt

end KleeneExists2


section KohlenbachDiscontinuity

/-- Given a sequence $u : \mathbb{N} \to \alpha$ and a sequence $f : \mathbb{N} \to \mathbb{N}$,
`kohlenbachSeq` is the sequence that freezes at $u(n_0)$ for the least $n_0 \le k$ with
$f(n_0) = 0$ if one exists, and equals $u(k)$ otherwise. -/
def kohlenbachSeq {α : Type*} (u : ℕ → α) (f : ℕ → ℕ) (k : ℕ) : α :=
  if h : ∃ n ≤ k, f n = 0 then u (Nat.find h) else u k

/-- Definitional expansion of `kohlenbachSeq` at $(u, f, k)$. -/
lemma kohlenbachSeq_def {α : Type*} (u : ℕ → α) (f : ℕ → ℕ) (k : ℕ) :
    kohlenbachSeq u f k = if h : ∃ n ≤ k, f n = 0 then u (Nat.find h) else u k :=
  rfl

/-- The limit point of `kohlenbachSeq`: it equals $u(n_0)$ for the least $n_0 \in \mathbb{N}$ with
$f(n_0) = 0$ if such an $n_0$ exists, and equals $x$ otherwise. -/
noncomputable def kohlenbachPoint {α : Type*} (x : α) (u : ℕ → α) (f : ℕ → ℕ) : α := by
  classical exact if h : ∃ n : ℕ, f n = 0 then u (Nat.find h) else x

/-- Definitional expansion of `kohlenbachPoint` at $(x, u, f)$. -/
lemma kohlenbachPoint_def {α : Type*} (x : α) (u : ℕ → α) (f : ℕ → ℕ) :
    kohlenbachPoint x u f =
      @dite α (∃ n : ℕ, f n = 0) (Classical.propDecidable _) (fun h ↦ u (Nat.find h))
        (fun _ ↦ x) :=
  rfl

/-- If $\exists n : \mathbb{N},\; f(n) = 0$, then `kohlenbachPoint` at $(x, u, f)$ equals
$u(\mathrm{Nat.find}(h))$ for the least zero of $f$. -/
lemma kohlenbachPoint_of_exists {α : Type*} (x : α) (u : ℕ → α) {f : ℕ → ℕ}
    (h : ∃ n : ℕ, f n = 0) :
    kohlenbachPoint x u f = u (Nat.find h) := by
  rw [kohlenbachPoint_def, dite_eq_left h]

/-- If $f(n) \ne 0$ for all $n \in \mathbb{N}$, then `kohlenbachPoint` at $(x, u, f)$ equals
$x$. -/
lemma kohlenbachPoint_of_forall_ne_zero {α : Type*} (x : α) (u : ℕ → α) {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, f n ≠ 0) :
    kohlenbachPoint x u f = x := by
  rw [kohlenbachPoint_def, dite_eq_right (not_exists.mpr hf)]

/-- If $\exists n \le k,\; f(n) = 0$, then `kohlenbachSeq` at $(u, f, k)$ equals
$u(\mathrm{Nat.find}(h))$ for the least zero of $f$ up to $k$. -/
lemma kohlenbachSeq_of_exists {α : Type*} (u : ℕ → α) {f : ℕ → ℕ} {k : ℕ}
    (h : ∃ n ≤ k, f n = 0) :
    kohlenbachSeq u f k = u (Nat.find h) := by
  rw [kohlenbachSeq_def, dite_eq_left h]

/-- If $f(n) \ne 0$ for all $n \le k$, then `kohlenbachSeq` at $(u, f, k)$ equals $u(k)$. -/
lemma kohlenbachSeq_of_forall_ne_zero {α : Type*} (u : ℕ → α) {f : ℕ → ℕ} {k : ℕ}
    (hf : ∀ n ≤ k, f n ≠ 0) :
    kohlenbachSeq u f k = u k := by
  rw [kohlenbachSeq_def, dite_eq_right (fun ⟨n, hnk, hfn⟩ ↦ hf n hnk hfn)]

/-- If $u_k \to x$ in a topological space $\alpha$, then for every
$f : \mathbb{N} \to \mathbb{N}$, the sequence `kohlenbachSeq` at $(u, f)$ converges to
`kohlenbachPoint` at $(x, u, f)$. -/
theorem tendsto_kohlenbachSeq {α : Type*} [TopologicalSpace α] {x : α} {u : ℕ → α}
    (hu : Filter.Tendsto u Filter.atTop (nhds x)) (f : ℕ → ℕ) :
    Filter.Tendsto (kohlenbachSeq u f) Filter.atTop (nhds (kohlenbachPoint x u f)) := by
  by_cases h : ∃ n : ℕ, f n = 0
  · rw [kohlenbachPoint_of_exists x u h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.find h)] with k hk
    have hk_ex : ∃ n ≤ k, f n = 0 := ⟨Nat.find h, hk, Nat.find_spec h⟩
    have hfind_eq : Nat.find hk_ex = Nat.find h :=
      le_antisymm (Nat.find_min' hk_ex ⟨hk, Nat.find_spec h⟩)
        (Nat.find_min' h (Nat.find_spec hk_ex).2)
    rw [kohlenbachSeq_of_exists u hk_ex, hfind_eq]
  · push Not at h
    rw [kohlenbachPoint_of_forall_ne_zero x u h]
    refine hu.congr' ?_
    filter_upwards with k
    exact (kohlenbachSeq_of_forall_ne_zero u (fun n _ ↦ h n)).symm

/-- Kohlenbach's functional reconstructing $(\exists^2)$ from a sequentially discontinuous function
$F : \mathbb{R} \to \mathbb{R}$ at $x$ with witness sequence $u$ and jump $\varepsilon > 0$. -/
noncomputable def kohlenbachExists2FromDiscontinuous (F : ℝ → ℝ) (x : ℝ) (u : ℕ → ℝ) (ε : ℝ)
    (f : ℕ → ℕ) : ℕ :=
  if ε ≤ |F (kohlenbachPoint x u f) - F x| then 0 else 1

/-- Definitional expansion of `kohlenbachExists2FromDiscontinuous` as a type-2 functional on
$\mathbb{N} \to \mathbb{N}$. -/
lemma kohlenbachExists2FromDiscontinuous_def (F : ℝ → ℝ) (x : ℝ) (u : ℕ → ℝ) (ε : ℝ) :
    kohlenbachExists2FromDiscontinuous F x u ε =
      fun f ↦ if ε ≤ |F (kohlenbachPoint x u f) - F x| then 0 else 1 :=
  rfl

/-- Pointwise evaluation formula for `kohlenbachExists2FromDiscontinuous`. -/
@[grind =]
lemma kohlenbachExists2FromDiscontinuous_apply (F : ℝ → ℝ) (x : ℝ) (u : ℕ → ℝ) (ε : ℝ)
    (f : ℕ → ℕ) :
    kohlenbachExists2FromDiscontinuous F x u ε f =
      if ε ≤ |F (kohlenbachPoint x u f) - F x| then 0 else 1 :=
  rfl

/-- `kohlenbachExists2FromDiscontinuous` at $(F, x, u, \varepsilon, f)$ equals $0$ if and only if
$\varepsilon \le |F(\mathrm{kohlenbachPoint}(x, u, f)) - F(x)|$. -/
@[simp, grind =]
lemma kohlenbachExists2FromDiscontinuous_eq_zero_iff (F : ℝ → ℝ) (x : ℝ) (u : ℕ → ℝ) (ε : ℝ)
    (f : ℕ → ℕ) :
    kohlenbachExists2FromDiscontinuous F x u ε f = 0 ↔
      ε ≤ |F (kohlenbachPoint x u f) - F x| := by
  rw [kohlenbachExists2FromDiscontinuous_apply]
  split_ifs with h <;> simp [h]

/-- `kohlenbachExists2FromDiscontinuous` at $(F, x, u, \varepsilon, f)$ equals $1$ if and only if
$|F(\mathrm{kohlenbachPoint}(x, u, f)) - F(x)| < \varepsilon$. -/
@[simp, grind =]
lemma kohlenbachExists2FromDiscontinuous_eq_one_iff (F : ℝ → ℝ) (x : ℝ) (u : ℕ → ℝ) (ε : ℝ)
    (f : ℕ → ℕ) :
    kohlenbachExists2FromDiscontinuous F x u ε f = 1 ↔
      |F (kohlenbachPoint x u f) - F x| < ε := by
  rw [kohlenbachExists2FromDiscontinuous_apply]
  split_ifs with h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

/-- If $F : \mathbb{R} \to \mathbb{R}$ satisfies $|F(u_k) - F(x)| \ge \varepsilon > 0$ for all $k$,
then `kohlenbachExists2FromDiscontinuous` applied to $(F, x, u, \varepsilon)$ satisfies
`IsKleeneExists2`. -/
theorem isKleeneExists2_kohlenbachExists2FromDiscontinuous {F : ℝ → ℝ} {x : ℝ} {u : ℕ → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hjump : ∀ k : ℕ, ε ≤ |F (u k) - F x|) :
    IsKleeneExists2 (kohlenbachExists2FromDiscontinuous F x u ε) := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [kohlenbachExists2FromDiscontinuous_apply]
    split_ifs <;> omega
  · rw [kohlenbachExists2FromDiscontinuous_eq_zero_iff]
    constructor
    · intro hle
      by_contra hnot
      push Not at hnot
      rw [kohlenbachPoint_of_forall_ne_zero x u hnot, sub_self, abs_zero] at hle
      linarith
    · intro hex
      rw [kohlenbachPoint_of_exists x u hex]
      exact hjump (Nat.find hex)

/-- Kohlenbach's discontinuity reduction: if $F : \mathbb{R} \to \mathbb{R}$ is sequentially
discontinuous at $x \in \mathbb{R}$, witnessed by $u_k \to x$ and $\varepsilon > 0$ with
$|F(u_k) - F(x)| \ge \varepsilon$ for all $k$, then there is an explicit reduction testing
$\exists n,\; f(n) = 0$ via $F$ on the limit of `kohlenbachSeq`. -/
theorem exists_kleeneExists2_of_seq_discontinuous {F : ℝ → ℝ} {x : ℝ} {u : ℕ → ℝ} {ε : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds x)) (hε : 0 < ε)
    (hjump : ∀ k : ℕ, ε ≤ |F (u k) - F x|) :
    ∃ y : (ℕ → ℕ) → ℝ,
      (∀ f : ℕ → ℕ, Filter.Tendsto (kohlenbachSeq u f) Filter.atTop (nhds (y f))) ∧
      IsKleeneExists2 (fun f ↦ if ε ≤ |F (y f) - F x| then 0 else 1) :=
  ⟨kohlenbachPoint x u, tendsto_kohlenbachSeq hu,
    isKleeneExists2_kohlenbachExists2FromDiscontinuous hε hjump⟩

/-- If $F : \mathbb{R} \to \mathbb{R}$ is not continuous at $x \in \mathbb{R}$, then there exist
a sequence $u : \mathbb{N} \to \mathbb{R}$ converging to $x$ and $\varepsilon > 0$ such that
$|F(u_k) - F(x)| \ge \varepsilon$ for all $k \in \mathbb{N}$ and
`kohlenbachExists2FromDiscontinuous` applied to $(F, x, u, \varepsilon)$ satisfies
`IsKleeneExists2`. -/
theorem exists_kohlenbachExists2FromDiscontinuous_of_not_continuousAt {F : ℝ → ℝ} {x : ℝ}
    (hF : ¬ ContinuousAt F x) :
    ∃ (u : ℕ → ℝ) (ε : ℝ),
      Filter.Tendsto u Filter.atTop (nhds x) ∧
      0 < ε ∧
      (∀ k : ℕ, ε ≤ |F (u k) - F x|) ∧
      IsKleeneExists2 (kohlenbachExists2FromDiscontinuous F x u ε) := by
  rw [Metric.continuousAt_iff] at hF
  push Not at hF
  rcases hF with ⟨ε, hε, hδ⟩
  choose u hu_dist hu_jump using fun k : ℕ ↦ hδ (1 / ((k : ℝ) + 1)) (by positivity)
  have hjump : ∀ k : ℕ, ε ≤ |F (u k) - F x| := by
    intro k
    simpa [Real.dist_eq] using hu_jump k
  refine ⟨u, ε, ?_, hε, hjump, isKleeneExists2_kohlenbachExists2FromDiscontinuous hε hjump⟩
  rw [Metric.tendsto_atTop]
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, fun k hk ↦ lt_trans (hu_dist k) (lt_of_le_of_lt ?_ hN)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)

/-- If $F : \mathbb{R} \to \mathbb{R}$ is not continuous on $\mathbb{R}$, then there exist
$x \in \mathbb{R}$, a sequence $u : \mathbb{N} \to \mathbb{R}$ converging to $x$, and
$\varepsilon > 0$ such that `kohlenbachExists2FromDiscontinuous` applied to $(F, x, u,
\varepsilon)$ satisfies `IsKleeneExists2`. -/
theorem exists_kohlenbachExists2FromDiscontinuous_of_not_continuous {F : ℝ → ℝ}
    (hF : ¬ Continuous F) :
    ∃ (x : ℝ) (u : ℕ → ℝ) (ε : ℝ),
      Filter.Tendsto u Filter.atTop (nhds x) ∧
      0 < ε ∧
      (∀ k : ℕ, ε ≤ |F (u k) - F x|) ∧
      IsKleeneExists2 (kohlenbachExists2FromDiscontinuous F x u ε) := by
  rw [continuous_iff_continuousAt] at hF
  push Not at hF
  rcases hF with ⟨x, hx⟩
  rcases exists_kohlenbachExists2FromDiscontinuous_of_not_continuousAt hx with
    ⟨u, ε, hu, hε, hjump, hE⟩
  exact ⟨x, u, ε, hu, hε, hjump, hE⟩

/-- Concrete active witness for Kohlenbach's discontinuity reduction: the right-step function
$F(t) = 1$ for $t > 0$ and $F(t) = 0$ for $t \le 0$ at $x = 0$ with $u_k = 1 / (k + 1)$ and
$\varepsilon = 1$ simultaneously satisfies $\neg \mathrm{ContinuousAt}\;F\;0$, $u_k \to 0$,
$1 \le |F(u_k) - F(0)|$ for all $k \in \mathbb{N}$, and `IsKleeneExists2` for
`kohlenbachExists2FromDiscontinuous` at $(F, 0, u, 1)$. -/
theorem kohlenbachExists2FromDiscontinuous_ite_pos_witness :
    ¬ ContinuousAt (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) 0 ∧
      Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        1 ≤ |(fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) (1 / ((k : ℝ) + 1)) -
          (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) 0|) ∧
      IsKleeneExists2
        (kohlenbachExists2FromDiscontinuous (fun t : ℝ ↦ if 0 < t then 1 else 0) 0
          (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 1) := by
  let F : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun k hk ↦ ?_⟩
    have hu_pos : 0 < u k := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    exact lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN
  have hFu : ∀ k : ℕ, F (u k) = 1 := fun k ↦ ite_eq_left (by positivity)
  have hF0 : F 0 = 0 := ite_eq_right (lt_irrefl 0)
  have hjump : ∀ k : ℕ, 1 ≤ |F (u k) - F 0| := by
    intro k
    rw [hFu k, hF0, sub_zero, abs_one]
  have hnc : ¬ ContinuousAt F 0 := by
    intro hcont
    have hlim0 : Filter.Tendsto (F ∘ u) Filter.atTop (nhds 0) := hF0 ▸ hcont.tendsto.comp hu
    have hlim1 : Filter.Tendsto (F ∘ u) Filter.atTop (nhds 1) :=
      (funext hFu : F ∘ u = fun _ : ℕ ↦ (1 : ℝ)) ▸ tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)
  exact ⟨hnc, hu, hjump, isKleeneExists2_kohlenbachExists2FromDiscontinuous zero_lt_one hjump⟩

end KohlenbachDiscontinuity


section SuslinAndKleeneExists3

/-- A type-2 functional $S : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ is a witness for the
Suslin functional $(\mathcal{S}^2)$ if $S(f) \le 1$ and
$S(f) = 0 \iff \exists g : \mathbb{N} \to \mathbb{N},\; \forall n,\; f(\overline{g}n) = 0$
for all $f : \mathbb{N} \to \mathbb{N}$. -/
def IsSuslinFunctional (S : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ f : ℕ → ℕ, S f ≤ 1) ∧
    ∀ f : ℕ → ℕ, (S f = 0 ↔ ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0)

/-- Definitional characterization of `IsSuslinFunctional`. -/
@[simp, grind =]
lemma isSuslinFunctional_iff {S : (ℕ → ℕ) → ℕ} :
    IsSuslinFunctional S ↔
      (∀ f : ℕ → ℕ, S f ≤ 1) ∧
        ∀ f : ℕ → ℕ, (S f = 0 ↔ ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0) :=
  Iff.rfl

/-- Any functional $S$ satisfying `IsSuslinFunctional` is bounded above by $1$ on every sequence
$f : \mathbb{N} \to \mathbb{N}$. -/
lemma IsSuslinFunctional.apply_le_one {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S) (f : ℕ → ℕ) :
    S f ≤ 1 :=
  hS.1 f

/-- For any functional $S$ satisfying `IsSuslinFunctional` and any sequence
$f : \mathbb{N} \to \mathbb{N}$, $S(f) = 0$ holds if and only if
$\exists g : \mathbb{N} \to \mathbb{N},\; \forall n : \mathbb{N},\; f(\overline{g}n) = 0$. -/
lemma IsSuslinFunctional.apply_eq_zero_iff {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S)
    (f : ℕ → ℕ) :
    S f = 0 ↔ ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0 :=
  hS.2 f

/-- For any functional $S$ satisfying `IsSuslinFunctional` and any sequence
$f : \mathbb{N} \to \mathbb{N}$, $S(f) = 1$ holds if and only if
$\forall g : \mathbb{N} \to \mathbb{N},\; \exists n : \mathbb{N},\; f(\overline{g}n) \ne 0$. -/
lemma IsSuslinFunctional.apply_eq_one_iff {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S)
    (f : ℕ → ℕ) :
    S f = 1 ↔ ∀ g : ℕ → ℕ, ∃ n : ℕ, f (encodeNatPrefix g n) ≠ 0 := by
  rw [eq_one_iff_of_le_one_of_eq_zero_iff (hS.apply_le_one f) (hS.apply_eq_zero_iff f)]
  push Not
  rfl

/-- The canonical classical witness for the Suslin functional $(\mathcal{S}^2)$, sending $f$ to $0$
if $\exists g : \mathbb{N} \to \mathbb{N},\; \forall n : \mathbb{N},\; f(\overline{g}n) = 0$ and to
$1$ otherwise. -/
noncomputable def suslinFunctional (f : ℕ → ℕ) : ℕ := by
  classical exact if ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0 then 0 else 1

/-- Definitional expansion of `suslinFunctional` on a sequence $f : \mathbb{N} \to \mathbb{N}$. -/
lemma suslinFunctional_def (f : ℕ → ℕ) :
    suslinFunctional f =
      @ite ℕ (∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0)
        (Classical.propDecidable _) 0 1 :=
  rfl

/-- The canonical functional `suslinFunctional` satisfies `IsSuslinFunctional`. -/
lemma isSuslinFunctional_suslinFunctional : IsSuslinFunctional suslinFunctional := by
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [suslinFunctional_def]
    split_ifs <;> omega
  · rw [suslinFunctional_def]
    split_ifs with h <;> simp [h]

/-- For every sequence $f : \mathbb{N} \to \mathbb{N}$, `suslinFunctional` at $f$ is at most
$1$. -/
lemma suslinFunctional_le_one (f : ℕ → ℕ) : suslinFunctional f ≤ 1 :=
  isSuslinFunctional_suslinFunctional.apply_le_one f

/-- For every sequence $f : \mathbb{N} \to \mathbb{N}$, `suslinFunctional` at $f$ equals $0$ if and
only if $\exists g : \mathbb{N} \to \mathbb{N},\; \forall n : \mathbb{N},\; f(\overline{g}n) =
0$. -/
@[simp, grind =]
lemma suslinFunctional_eq_zero_iff (f : ℕ → ℕ) :
    suslinFunctional f = 0 ↔ ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0 :=
  isSuslinFunctional_suslinFunctional.apply_eq_zero_iff f

/-- For every sequence $f : \mathbb{N} \to \mathbb{N}$, `suslinFunctional` at $f$ equals $1$ if and
only if $\forall g : \mathbb{N} \to \mathbb{N},\; \exists n : \mathbb{N},\; f(\overline{g}n) \ne
0$. -/
@[simp, grind =]
lemma suslinFunctional_eq_one_iff (f : ℕ → ℕ) :
    suslinFunctional f = 1 ↔ ∀ g : ℕ → ℕ, ∃ n : ℕ, f (encodeNatPrefix g n) ≠ 0 :=
  isSuslinFunctional_suslinFunctional.apply_eq_one_iff f

/-- Any functional satisfying `IsSuslinFunctional` is equal to `suslinFunctional`. -/
lemma IsSuslinFunctional.eq_suslinFunctional {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S) :
    S = suslinFunctional := by
  funext f
  by_cases h : ∃ g : ℕ → ℕ, ∀ n : ℕ, f (encodeNatPrefix g n) = 0
  · rw [(hS.apply_eq_zero_iff f).2 h, (suslinFunctional_eq_zero_iff f).2 h]
  · push Not at h
    rw [(hS.apply_eq_one_iff f).2 h, (suslinFunctional_eq_one_iff f).2 h]

/-- There exists a type-2 functional satisfying `IsSuslinFunctional`. -/
lemma exists_isSuslinFunctional : ∃ S : (ℕ → ℕ) → ℕ, IsSuslinFunctional S :=
  ⟨suslinFunctional, isSuslinFunctional_suslinFunctional⟩

/-- There exists a type-2 functional that does not satisfy `IsSuslinFunctional`. -/
lemma exists_not_isSuslinFunctional : ∃ S : (ℕ → ℕ) → ℕ, ¬ IsSuslinFunctional S := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h1 := (h.apply_eq_one_iff (fun _ ↦ 1)).2 (fun _ ↦ ⟨0, one_ne_zero⟩)
  exact zero_ne_one h1

/-- Auxiliary sequence transformation embedding a $\Sigma_1^0$ question $\exists m,\; f(m) = 0$
into a $\Sigma_1^1$ normal form by evaluating $f(m)$ on codes of singleton lists $[m]$ and
returning $0$ on all other codes. -/
def suslinToKleeneAux (f : ℕ → ℕ) (code : ℕ) : ℕ :=
  match Encodable.decode (α := List ℕ) code with
  | some [m] => f m
  | _ => 0

/-- Definitional expansion of `suslinToKleeneAux` at $(f, \mathrm{code})$. -/
lemma suslinToKleeneAux_def (f : ℕ → ℕ) (code : ℕ) :
    suslinToKleeneAux f code =
      match Encodable.decode (α := List ℕ) code with
      | some [m] => f m
      | _ => 0 :=
  rfl

/-- Evaluating `suslinToKleeneAux` at code $0$ (decoding to the empty list $[]$) returns $0$. -/
@[simp, grind =]
lemma suslinToKleeneAux_zero (f : ℕ → ℕ) :
    suslinToKleeneAux f 0 = 0 := by
  rw [suslinToKleeneAux_def, ← encodeNatPrefix_zero (fun _ ↦ 0), decode_encodeNatPrefix]
  rfl

/-- Evaluating `suslinToKleeneAux` on the length-$1$ prefix code `encodeNatPrefix` of $g$ at $1$
returns $f(g(0))$. -/
@[simp, grind =]
lemma suslinToKleeneAux_encodeNatPrefix_one (f g : ℕ → ℕ) :
    suslinToKleeneAux f (encodeNatPrefix g 1) = f (g 0) := by
  simp [suslinToKleeneAux_def]

/-- Evaluating `suslinToKleeneAux` on the length-$n$ prefix code `encodeNatPrefix` of $g$ for
$n \ne 1$ returns $0$. -/
lemma suslinToKleeneAux_encodeNatPrefix_ne_one (f g : ℕ → ℕ) {n : ℕ} (hn : n ≠ 1) :
    suslinToKleeneAux f (encodeNatPrefix g n) = 0 := by
  rw [suslinToKleeneAux_def, decode_encodeNatPrefix]
  split
  · rename_i m h_eq
    have hlen := congr_arg List.length (Option.some.inj h_eq)
    simp only [List.length_ofFn, List.length_singleton] at hlen
    exact absurd hlen hn
  · rfl

/-- Every Suslin functional $S$ satisfying `IsSuslinFunctional` induces a functional
$f \mapsto S(\mathrm{suslinToKleeneAux}(f))$ via `suslinToKleeneAux` satisfying
`IsKleeneExists2`. -/
theorem IsSuslinFunctional.isKleeneExists2_comp {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S) :
    IsKleeneExists2 (fun f ↦ S (suslinToKleeneAux f)) := by
  refine ⟨fun f ↦ hS.apply_le_one (suslinToKleeneAux f), fun f ↦ ?_⟩
  rw [hS.apply_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g 0, ?_⟩
    simpa [suslinToKleeneAux_encodeNatPrefix_one] using hg 1
  · rintro ⟨m, hm⟩
    refine ⟨fun _ ↦ m, fun n ↦ ?_⟩
    by_cases hn : n = 1
    · subst hn
      simpa [suslinToKleeneAux_encodeNatPrefix_one] using hm
    · exact suslinToKleeneAux_encodeNatPrefix_ne_one f (fun _ ↦ m) hn

/-- The reduction map `suslinToKleeneAux` is continuous on Baire space $\mathbb{N} \to \mathbb{N}$
equipped with the product topology. -/
theorem continuous_suslinToKleeneAux :
    Continuous suslinToKleeneAux := by
  rw [continuous_pi_iff]
  intro code
  simp only [suslinToKleeneAux_def]
  split
  · exact continuous_apply _
  · exact continuous_const

/-- No functional $S : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ satisfying `IsSuslinFunctional`
is continuous on Baire space $\mathbb{N} \to \mathbb{N}$. -/
theorem IsSuslinFunctional.not_continuous {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S) :
    ¬ Continuous S := by
  intro hScont
  exact hS.isKleeneExists2_comp.not_continuous (hScont.comp continuous_suslinToKleeneAux)

/-- A type-3 functional $E_3 : ((\mathbb{N} \to \mathbb{N}) \to \mathbb{N}) \to \mathbb{N}$ is a
witness for Kleene's third-order quantifier $(\exists^3)$ if $E_3(Y) \le 1$ and
$E_3(Y) = 0 \iff \exists f : \mathbb{N} \to \mathbb{N},\; Y(f) = 0$ for all
$Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
def IsKleeneExists3 (E₃ : ((ℕ → ℕ) → ℕ) → ℕ) : Prop :=
  (∀ Y : (ℕ → ℕ) → ℕ, E₃ Y ≤ 1) ∧ ∀ Y : (ℕ → ℕ) → ℕ, (E₃ Y = 0 ↔ ∃ f : ℕ → ℕ, Y f = 0)

/-- Definitional characterization of `IsKleeneExists3`. -/
@[simp, grind =]
lemma isKleeneExists3_iff {E₃ : ((ℕ → ℕ) → ℕ) → ℕ} :
    IsKleeneExists3 E₃ ↔
      (∀ Y : (ℕ → ℕ) → ℕ, E₃ Y ≤ 1) ∧
        ∀ Y : (ℕ → ℕ) → ℕ, (E₃ Y = 0 ↔ ∃ f : ℕ → ℕ, Y f = 0) :=
  Iff.rfl

/-- Any functional $E_3$ satisfying `IsKleeneExists3` is bounded above by $1$ on every input
functional $Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
lemma IsKleeneExists3.apply_le_one {E₃ : ((ℕ → ℕ) → ℕ) → ℕ} (hE₃ : IsKleeneExists3 E₃)
    (Y : (ℕ → ℕ) → ℕ) :
    E₃ Y ≤ 1 :=
  hE₃.1 Y

/-- For any functional $E_3$ satisfying `IsKleeneExists3` and any
$Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$, $E_3(Y) = 0$ holds if and only if
$\exists f : \mathbb{N} \to \mathbb{N},\; Y(f) = 0$. -/
lemma IsKleeneExists3.apply_eq_zero_iff {E₃ : ((ℕ → ℕ) → ℕ) → ℕ} (hE₃ : IsKleeneExists3 E₃)
    (Y : (ℕ → ℕ) → ℕ) :
    E₃ Y = 0 ↔ ∃ f : ℕ → ℕ, Y f = 0 :=
  hE₃.2 Y

/-- For any functional $E_3$ satisfying `IsKleeneExists3` and any
$Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$, $E_3(Y) = 1$ holds if and only if
$\forall f : \mathbb{N} \to \mathbb{N},\; Y(f) \ne 0$. -/
lemma IsKleeneExists3.apply_eq_one_iff {E₃ : ((ℕ → ℕ) → ℕ) → ℕ} (hE₃ : IsKleeneExists3 E₃)
    (Y : (ℕ → ℕ) → ℕ) :
    E₃ Y = 1 ↔ ∀ f : ℕ → ℕ, Y f ≠ 0 :=
  (eq_one_iff_of_le_one_of_eq_zero_iff (hE₃.apply_le_one Y) (hE₃.apply_eq_zero_iff Y)).trans
    not_exists

/-- The canonical classical witness for Kleene's third-order quantifier $(\exists^3)$, sending $Y$
to $0$ if $\exists f : \mathbb{N} \to \mathbb{N},\; Y(f) = 0$ and to $1$ otherwise. -/
noncomputable def kleeneExists3 (Y : (ℕ → ℕ) → ℕ) : ℕ := by
  classical exact if ∃ f : ℕ → ℕ, Y f = 0 then 0 else 1

/-- Definitional expansion of `kleeneExists3` on a functional
$Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$. -/
lemma kleeneExists3_def (Y : (ℕ → ℕ) → ℕ) :
    kleeneExists3 Y = @ite ℕ (∃ f : ℕ → ℕ, Y f = 0) (Classical.propDecidable _) 0 1 :=
  rfl

/-- The canonical functional `kleeneExists3` satisfies `IsKleeneExists3`. -/
lemma isKleeneExists3_kleeneExists3 : IsKleeneExists3 kleeneExists3 := by
  refine ⟨fun Y ↦ ?_, fun Y ↦ ?_⟩
  · rw [kleeneExists3_def]
    split_ifs <;> omega
  · rw [kleeneExists3_def]
    split_ifs with h <;> simp [h]

/-- For every functional $Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$, `kleeneExists3` at $Y$
is at most $1$. -/
lemma kleeneExists3_le_one (Y : (ℕ → ℕ) → ℕ) : kleeneExists3 Y ≤ 1 :=
  isKleeneExists3_kleeneExists3.apply_le_one Y

/-- For every functional $Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$, `kleeneExists3` at $Y$
equals $0$ if and only if $\exists f : \mathbb{N} \to \mathbb{N},\; Y(f) = 0$. -/
@[simp, grind =]
lemma kleeneExists3_eq_zero_iff (Y : (ℕ → ℕ) → ℕ) :
    kleeneExists3 Y = 0 ↔ ∃ f : ℕ → ℕ, Y f = 0 :=
  isKleeneExists3_kleeneExists3.apply_eq_zero_iff Y

/-- For every functional $Y : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$, `kleeneExists3` at $Y$
equals $1$ if and only if $\forall f : \mathbb{N} \to \mathbb{N},\; Y(f) \ne 0$. -/
@[simp, grind =]
lemma kleeneExists3_eq_one_iff (Y : (ℕ → ℕ) → ℕ) :
    kleeneExists3 Y = 1 ↔ ∀ f : ℕ → ℕ, Y f ≠ 0 :=
  isKleeneExists3_kleeneExists3.apply_eq_one_iff Y

/-- Any functional satisfying `IsKleeneExists3` is equal to `kleeneExists3`. -/
lemma IsKleeneExists3.eq_kleeneExists3 {E₃ : ((ℕ → ℕ) → ℕ) → ℕ} (hE₃ : IsKleeneExists3 E₃) :
    E₃ = kleeneExists3 := by
  funext Y
  by_cases h : ∃ f : ℕ → ℕ, Y f = 0
  · rw [(hE₃.apply_eq_zero_iff Y).2 h, (kleeneExists3_eq_zero_iff Y).2 h]
  · push Not at h
    rw [(hE₃.apply_eq_one_iff Y).2 h, (kleeneExists3_eq_one_iff Y).2 h]

/-- There exists a type-3 functional satisfying `IsKleeneExists3`. -/
lemma exists_isKleeneExists3 : ∃ E₃ : ((ℕ → ℕ) → ℕ) → ℕ, IsKleeneExists3 E₃ :=
  ⟨kleeneExists3, isKleeneExists3_kleeneExists3⟩

/-- There exists a type-3 functional that does not satisfy `IsKleeneExists3`. -/
lemma exists_not_isKleeneExists3 : ∃ E₃ : ((ℕ → ℕ) → ℕ) → ℕ, ¬ IsKleeneExists3 E₃ := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h1 := (h.apply_eq_one_iff (fun _ ↦ 1)).2 (fun _ ↦ one_ne_zero)
  exact zero_ne_one h1

/-- Every functional $E_3$ satisfying `IsKleeneExists3` induces a functional satisfying
`IsKleeneExists2` by testing $g \mapsto f(g(0))$. -/
theorem IsKleeneExists3.isKleeneExists2_comp {E₃ : ((ℕ → ℕ) → ℕ) → ℕ}
    (hE₃ : IsKleeneExists3 E₃) :
    IsKleeneExists2 (fun f ↦ E₃ (fun g ↦ f (g 0))) := by
  refine ⟨fun f ↦ hE₃.apply_le_one _, fun f ↦ ?_⟩
  rw [hE₃.apply_eq_zero_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g 0, hg⟩, fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩⟩

/-- Every functional $E_3$ satisfying `IsKleeneExists3` induces a functional satisfying
`IsSuslinFunctional`. -/
theorem IsKleeneExists3.isSuslinFunctional_comp {E₃ : ((ℕ → ℕ) → ℕ) → ℕ}
    (hE₃ : IsKleeneExists3 E₃) :
    IsSuslinFunctional
      (fun f ↦ E₃ (fun g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1))) := by
  have hE₂ := hE₃.isKleeneExists2_comp
  refine ⟨fun f ↦ hE₃.apply_le_one _, fun f ↦ ?_⟩
  rw [hE₃.apply_eq_zero_iff]
  refine Iff.symm (exists_congr (fun g ↦ ?_))
  have h1 := hE₂.apply_eq_one_iff (fun n ↦ 1 - min (f (encodeNatPrefix g n)) 1)
  have hle := hE₂.apply_le_one (fun n ↦ 1 - min (f (encodeNatPrefix g n)) 1)
  dsimp at h1 hle
  have hα : ∀ n : ℕ, (f (encodeNatPrefix g n) = 0 ↔
      1 - min (f (encodeNatPrefix g n)) 1 ≠ 0) := fun n ↦ by omega
  simp only [hα, ← h1]
  omega

end SuslinAndKleeneExists3
