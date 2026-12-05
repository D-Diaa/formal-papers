module

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.ComputableAnalysis.WeihrauchDegree.Basic
public import PaperLib.Computability.ComputableAnalysis.WeihrauchDegree.Lattice

/-!
# Canonical Omniscience Problems and the Parallelization Equivalence for $\mathrm{WKL}$

This module defines the canonical omniscience, binary-tree compactness, and limit problems in the
Weihrauch lattice and establishes the strong Weihrauch equivalence between countably parallelized
Lesser Limited Omniscience and Weak König's Lemma on top of `EffectiveEncoding`,
`Weihrauch.Problem`, and `WeihrauchDegree`:

- Bounded-prefix Type-2 computability criterion (`isType2Computable_of_bounded_prefix`) for total
  stream operators whose output coordinates depend computably on a computable prefix length of the
  input stream.
- Canonical computational problems (`lpoProblem`, `IsAtMostOneNonzero`, `llpoProblem`,
  `treeOfCantor`, `wklProblem`, `limProblem`) alongside `Weihrauch.Problem.idBaire`.
- Strong Weihrauch equivalence $\widehat{\mathrm{LLPO}} \equiv_{\mathrm{sW}} \mathrm{WKL}$
  (`strongWeihrauchReducible_parallelize_llpo_wkl`,
  `strongWeihrauchReducible_wkl_parallelize_llpo`,
  `strongWeihrauchEquiv_parallelize_llpo_wkl`, `weihrauchEquiv_parallelize_llpo_wkl`,
  `parallelizeClosure_llpoProblem_degree`).

## Main declarations

- `Computability.isType2Computable_of_bounded_prefix`: Type-2 computability of total stream
  operators reading a computably bounded prefix of the input stream.
- `Computability.lpoProblem`, `Computability.IsAtMostOneNonzero`, `Computability.llpoProblem`,
  `Computability.treeOfCantor`, `Computability.wklProblem`, `Computability.limProblem`:
  canonical computational problems on `Weihrauch.Problem`.
- `Computability.strongWeihrauchReducible_parallelize_llpo_wkl`,
  `Computability.strongWeihrauchReducible_wkl_parallelize_llpo`,
  `Computability.strongWeihrauchEquiv_parallelize_llpo_wkl`,
  `Computability.weihrauchEquiv_parallelize_llpo_wkl`,
  `Computability.parallelizeClosure_llpoProblem_degree`: parallelization equivalence between
  $\widehat{\mathrm{LLPO}}$ and $\mathrm{WKL}$.
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Bounded-prefix Type-2 computability and private stream combinators -/

section BoundedPrefixCombinators

private lemma primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a ↦ (f a).all (g a) := by
  have hstep : Primrec fun p : α × (Bool × Bool) ↦ p.2.1 && p.2.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr (Primrec.list_map hf hg) (Primrec.const true) hstep.to₂).of_eq
    fun a ↦ ?_
  induction f a with | nil => rfl | cons _ _ ih => simp [ih]

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a ↦ (f a).any (g a) := by
  refine (Primrec.not.comp (primrec_list_all hf (Primrec.not.comp hg).to₂)).of_eq fun a ↦ ?_
  induction f a with | nil => rfl | cons _ _ ih => simp [ih]

/-- A total Type-2 stream operator `p ↦ (i ↦ g (prefixWord p (bound i)) i)` whose output
coordinate `i` is computed by a computable function `g` from the first `bound i` entries of `p`,
with `bound` computable, is Type-2 computable. -/
theorem isType2Computable_of_bounded_prefix
    {bound : ℕ → ℕ} {g : List ℕ → ℕ → ℕ} (hbound : Computable bound) (hg : Computable₂ g) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun i ↦ g (prefixWord p (bound i)) i) := by
  let step : List ℕ → ℕ → Option ℕ := fun w i ↦
    bif decide (bound i ≤ w.length) then some (g (w.take (bound i)) i) else none
  have hle : Computable fun wi : List ℕ × ℕ ↦ decide (bound wi.2 ≤ wi.1.length) :=
    Primrec.nat_le.decide.to_comp.comp (hbound.comp Computable.snd)
      (Computable.list_length.comp Computable.fst)
  have htake : Computable fun wi : List ℕ × ℕ ↦ wi.1.take (bound wi.2) :=
    Primrec.list_take.to_comp.comp (hbound.comp Computable.snd) Computable.fst
  have hcomp : Computable₂ step :=
    (Computable.cond hle (Computable.option_some.comp (hg.comp htake Computable.snd))
      (Computable.const none)).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv i _ hb ↦ by
    dsimp only [step] at hb ⊢
    cases hbu : decide (bound i ≤ u.length) <;>
      simp only [hbu, Bool.cond_false, Bool.cond_true] at hb
    · cases hb
    · have hbu' := of_decide_eq_true hbu
      have hbv := decide_eq_true (hbu'.trans huv.length_le)
      have htake_eq : v.take (bound i) = u.take (bound i) := by
        rcases huv with ⟨t, rfl⟩; exact List.take_append_of_le_length hbu'
      simpa [hbv, htake_eq] using hb
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun h i ↦ ⟨bound i,
      by simp [step, List.take_of_length_le (length_prefixWord p (bound i)).le, h i]⟩,
    fun h i ↦ ?_⟩
  obtain ⟨n, hn⟩ := h i; dsimp only [step] at hn
  cases hbn : decide (bound i ≤ (prefixWord p n).length) <;>
    simp only [hbn, Bool.cond_false, Bool.cond_true] at hn
  · cases hn
  · have hbn' : bound i ≤ n := by have h1 := of_decide_eq_true hbn; rwa [length_prefixWord] at h1
    rcases (prefixWord_isPrefix_iff (p := p)).mpr hbn' with ⟨t, ht⟩
    have hlen := length_prefixWord p (bound i)
    rw [← ht, List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le] at hn
    exact (Option.some.inj hn).symm

private lemma nat_pair_le_pair {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.pair a₁ b₁ ≤ Nat.pair a₂ b₂ := by
  simp only [Nat.pair]; split_ifs
  · gcongr
  · have : b₁ * b₁ + a₁ ≤ a₂ * a₂ + a₂ := by nlinarith
    omega
  · nlinarith
  · nlinarith

private def powTwo : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * powTwo n

private lemma powTwo_succ (n : ℕ) : powTwo (n + 1) = 2 * powTwo n := rfl

private lemma primrec_powTwo : Primrec powTwo :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with | zero => rfl | succ _ ih => simp [powTwo, ih]

private lemma binaryWordEquiv_symm_lt_powTwo (w : List Bool) :
    binaryWordEquiv.symm w < powTwo (w.length + 1) := by
  suffices binaryWordEquiv.symm w + 2 ≤ powTwo (w.length + 1) by omega
  induction w with
  | nil => simp [powTwo]
  | cons b u ih =>
    cases b <;>
      simp only [binaryWordEquiv_symm_cons, List.length_cons, powTwo_succ (u.length + 1),
        Bool.false_eq_true, ↓reduceIte] <;> omega

end BoundedPrefixCombinators

/-! ### Canonical computational problems -/

section CanonicalProblems

/-- The Limited Principle of Omniscience $\mathrm{LPO} : (\mathbb{N}^\mathbb{N},
\mathrm{id}_{\mathbb{N}^\mathbb{N}}) \to (\mathrm{Bool}, \delta_{\{0, 1\}})$, returning `true` if
$\exists n \in \mathbb{N},\, p(n) \ne 0$ and `false` if $\forall n \in \mathbb{N},\, p(n) = 0$. -/
noncomputable def lpoProblem : Problem (ℕ → ℕ) Bool where
  ρX := Representation.idBaire
  ρY := Representation.bool
  toMultifunction := ⟨fun p ↦ by classical exact {decide (∃ n : ℕ, p n ≠ 0)}⟩

/-- Definitional equality for `lpoProblem`. -/
theorem lpoProblem_def : lpoProblem = ⟨Representation.idBaire, Representation.bool,
    ⟨fun p ↦ by classical exact {decide (∃ n : ℕ, p n ≠ 0)}⟩⟩ := by rfl

/-- The input representation of `lpoProblem` is the identity Baire representation. -/
@[simp, grind =] theorem lpoProblem_ρX : lpoProblem.ρX = Representation.idBaire := by rfl

/-- The output representation of `lpoProblem` is `Representation.bool`. -/
@[simp, grind =] theorem lpoProblem_ρY : lpoProblem.ρY = Representation.bool := by rfl

/-- A Boolean `b` is a valid `lpoProblem` output on `p` iff `b = true` coincides with the existence
of a nonzero coordinate of `p`. -/
@[simp, grind =] theorem mem_lpoProblem_toMultifunction_iff {p : ℕ → ℕ} {b : Bool} :
    b ∈ lpoProblem.toMultifunction p ↔ (b = true ↔ ∃ n : ℕ, p n ≠ 0) := by
  classical rw [lpoProblem_def]; simp only [Set.mem_singleton_iff]
  cases b <;> simp

/-- `lpoProblem` is total on Baire space. -/
theorem lpoProblem_dom : lpoProblem.dom = Set.univ := by
  ext p; rw [Problem.dom_eq, Multifunction.mem_dom_iff]; simp only [Set.mem_univ, iff_true]
  by_cases h : ∃ n : ℕ, p n ≠ 0 <;> [exact ⟨true, by simp [h]⟩; exact ⟨false, by simp [h]⟩]

/-- Domain condition $|\{n \in \mathbb{N} : p(n) \ne 0\}| \le 1$ for the Lesser Limited Principle
of Omniscience, expressed via `Set.encard ≤ 1`. -/
def IsAtMostOneNonzero (p : ℕ → ℕ) : Prop := {n : ℕ | p n ≠ 0}.encard ≤ 1

/-- Definitional equality for `IsAtMostOneNonzero`. -/
theorem isAtMostOneNonzero_def (p : ℕ → ℕ) :
    IsAtMostOneNonzero p = ({n : ℕ | p n ≠ 0}.encard ≤ 1) := by rfl

/-- A stream satisfies `IsAtMostOneNonzero` iff any two nonzero coordinates have the same index. -/
@[simp, grind =] theorem isAtMostOneNonzero_iff {p : ℕ → ℕ} :
    IsAtMostOneNonzero p ↔ ∀ ⦃m n : ℕ⦄, p m ≠ 0 → p n ≠ 0 → m = n := by
  rw [isAtMostOneNonzero_def, Set.encard_le_one_iff]; rfl

/-- Positive non-vacuity witness: there exists a stream in Baire space with at most one nonzero
entry. -/
theorem exists_isAtMostOneNonzero : ∃ p : ℕ → ℕ, IsAtMostOneNonzero p :=
  ⟨fun _ ↦ 0, isAtMostOneNonzero_iff.mpr fun _ _ hm _ ↦ absurd rfl hm⟩

/-- Negative non-tautology witness: the constant-`1` stream violates `IsAtMostOneNonzero`. -/
theorem exists_not_isAtMostOneNonzero : ∃ p : ℕ → ℕ, ¬ IsAtMostOneNonzero p := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have heq := isAtMostOneNonzero_iff.mp h (m := 0) (n := 1) one_ne_zero one_ne_zero; omega

/-- The Lesser Limited Principle of Omniscience $\mathrm{LLPO} : \subseteq
(\mathbb{N}^\mathbb{N}, \mathrm{id}_{\mathbb{N}^\mathbb{N}}) \rightrightarrows
(\mathrm{Bool}, \delta_{\{0, 1\}})$ on streams with at most one nonzero coordinate. -/
def llpoProblem : Problem (ℕ → ℕ) Bool where
  ρX := Representation.idBaire
  ρY := Representation.bool
  toMultifunction := ⟨fun p ↦ {b : Bool | IsAtMostOneNonzero p ∧
    (if b then ∀ k : ℕ, p (2 * k + 1) = 0 else ∀ k : ℕ, p (2 * k) = 0)}⟩

/-- Definitional equality for `llpoProblem`. -/
theorem llpoProblem_def : llpoProblem = ⟨Representation.idBaire, Representation.bool,
    ⟨fun p ↦ {b : Bool | IsAtMostOneNonzero p ∧
      (if b then ∀ k : ℕ, p (2 * k + 1) = 0 else ∀ k : ℕ, p (2 * k) = 0)}⟩⟩ := by rfl

/-- The input representation of `llpoProblem` is the identity Baire representation. -/
@[simp, grind =] theorem llpoProblem_ρX : llpoProblem.ρX = Representation.idBaire := by rfl

/-- The output representation of `llpoProblem` is `Representation.bool`. -/
@[simp, grind =] theorem llpoProblem_ρY : llpoProblem.ρY = Representation.bool := by rfl

/-- `false` is a valid `llpoProblem` output on `p` iff `p` has at most one nonzero entry and
vanishes at all even indices. -/
@[simp, grind =] theorem false_mem_llpoProblem_toMultifunction_iff {p : ℕ → ℕ} :
    false ∈ llpoProblem.toMultifunction p ↔ IsAtMostOneNonzero p ∧ ∀ k : ℕ, p (2 * k) = 0 := by
  simp [llpoProblem_def]

/-- `true` is a valid `llpoProblem` output on `p` iff `p` has at most one nonzero entry and
vanishes at all odd indices. -/
@[simp, grind =] theorem true_mem_llpoProblem_toMultifunction_iff {p : ℕ → ℕ} :
    true ∈ llpoProblem.toMultifunction p ↔ IsAtMostOneNonzero p ∧ ∀ k : ℕ, p (2 * k + 1) = 0 := by
  simp [llpoProblem_def]

/-- On the all-zero stream, both `false` and `true` are valid outputs of `llpoProblem`. -/
@[simp] theorem llpoProblem_toMultifunction_zero :
    llpoProblem.toMultifunction (fun _ ↦ 0) = {false, true} := by
  ext b; cases b <;> simp

/-- The domain of `llpoProblem` is the set of streams with at most one nonzero coordinate. -/
theorem llpoProblem_dom : llpoProblem.dom = {p : ℕ → ℕ | IsAtMostOneNonzero p} := by
  ext p; rw [Problem.dom_eq, Multifunction.mem_dom_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hp ↦ ?_⟩
  · cases b <;> [exact (false_mem_llpoProblem_toMultifunction_iff.mp hb).1;
      exact (true_mem_llpoProblem_toMultifunction_iff.mp hb).1]
  · by_cases heven : ∀ k : ℕ, p (2 * k) = 0
    · exact ⟨false, false_mem_llpoProblem_toMultifunction_iff.mpr ⟨hp, heven⟩⟩
    · push Not at heven; obtain ⟨k₀, hk₀⟩ := heven
      refine ⟨true, true_mem_llpoProblem_toMultifunction_iff.mpr ⟨hp, fun k ↦ ?_⟩⟩
      by_contra hk; have := isAtMostOneNonzero_iff.mp hp hk₀ hk; omega

/-- Set of finite binary words $T_c \subseteq \mathrm{List}\,\mathrm{Bool}$ encoded by a Cantor
stream $c : \mathbb{N} \to \mathrm{Bool}$ via `binaryWordEquiv`. -/
def treeOfCantor (c : ℕ → Bool) : Set (List Bool) :=
  {w : List Bool | c (binaryWordEquiv.symm w) = true}

/-- Definitional equality for `treeOfCantor`. -/
theorem treeOfCantor_def (c : ℕ → Bool) :
    treeOfCantor c = {w : List Bool | c (binaryWordEquiv.symm w) = true} := by rfl

/-- A finite binary word `w` belongs to `treeOfCantor c` iff `c` takes the value `true` at the
dyadic code `binaryWordEquiv.symm w`. -/
@[simp, grind =] theorem mem_treeOfCantor_iff {c : ℕ → Bool} {w : List Bool} :
    w ∈ treeOfCantor c ↔ c (binaryWordEquiv.symm w) = true := Iff.rfl

/-- Weak König's Lemma $\mathrm{WKL} : \subseteq (\{0, 1\}^\mathbb{N},
\delta_{\{0, 1\}^\mathbb{N}}) \rightrightarrows (\{0, 1\}^\mathbb{N},
\delta_{\{0, 1\}^\mathbb{N}})$, mapping every Cantor code of an infinite binary tree to its
nonempty set of infinite paths. -/
noncomputable def wklProblem : Problem (ℕ → Bool) (ℕ → Bool) where
  ρX := Representation.cantor
  ρY := Representation.cantor
  toMultifunction := ⟨fun c ↦ by
    classical
    exact if IsBinaryTree (treeOfCantor c) ∧ (treeOfCantor c).Infinite
      then infinitePaths (treeOfCantor c) else ∅⟩

/-- Definitional equality for `wklProblem`. -/
theorem wklProblem_def : wklProblem = ⟨Representation.cantor, Representation.cantor, ⟨fun c ↦ by
    classical
    exact if IsBinaryTree (treeOfCantor c) ∧ (treeOfCantor c).Infinite
      then infinitePaths (treeOfCantor c) else ∅⟩⟩ := by rfl

/-- The input representation of `wklProblem` is `Representation.cantor`. -/
@[simp, grind =] theorem wklProblem_ρX : wklProblem.ρX = Representation.cantor := by rfl

/-- The output representation of `wklProblem` is `Representation.cantor`. -/
@[simp, grind =] theorem wklProblem_ρY : wklProblem.ρY = Representation.cantor := by rfl

/-- An infinite binary sequence `X` is a valid `wklProblem` output on `c` iff `treeOfCantor c` is
an infinite binary tree and `X` is an infinite path through it. -/
@[simp, grind =] theorem mem_wklProblem_toMultifunction_iff {c X : ℕ → Bool} :
    X ∈ wklProblem.toMultifunction c ↔
      IsBinaryTree (treeOfCantor c) ∧ (treeOfCantor c).Infinite ∧
        X ∈ infinitePaths (treeOfCantor c) := by
  classical rw [wklProblem_def]; dsimp only; split_ifs with h
  · exact ⟨fun hX ↦ ⟨h.1, h.2, hX⟩, fun ⟨_, _, hX⟩ ↦ hX⟩
  · exact ⟨fun hX ↦ False.elim hX, fun ⟨h1, h2, _⟩ ↦ False.elim (h ⟨h1, h2⟩)⟩

/-- The domain of `wklProblem` consists of all Cantor codes of infinite binary trees. -/
theorem wklProblem_dom :
    wklProblem.dom =
      {c : ℕ → Bool | IsBinaryTree (treeOfCantor c) ∧ (treeOfCantor c).Infinite} := by
  ext c; rw [Problem.dom_eq, Multifunction.mem_dom_iff]
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun ⟨hT, hinf⟩ ↦ ?_⟩
  · obtain ⟨hT, hinf, -⟩ := mem_wklProblem_toMultifunction_iff.mp hX; exact ⟨hT, hinf⟩
  · obtain ⟨X, hX⟩ := hT.nonempty_infinitePaths hinf
    exact ⟨X, mem_wklProblem_toMultifunction_iff.mpr ⟨hT, hinf, hX⟩⟩

/-- The Baire-space limit operator $\lim : \subseteq ((\mathbb{N}^\mathbb{N})^\mathbb{N},
\mathrm{id}_{\mathbb{N}^\mathbb{N}}^\mathbb{N}) \to (\mathbb{N}^\mathbb{N},
\mathrm{id}_{\mathbb{N}^\mathbb{N}})$ mapping every convergent sequence of streams to its limit. -/
def limProblem : Problem (ℕ → ℕ → ℕ) (ℕ → ℕ) where
  ρX := Representation.idBaire.seqRep
  ρY := Representation.idBaire
  toMultifunction := ⟨fun ps ↦ {q : ℕ → ℕ | Filter.Tendsto ps Filter.atTop (𝓝 q)}⟩

/-- Definitional equality for `limProblem`. -/
theorem limProblem_def : limProblem = ⟨Representation.idBaire.seqRep, Representation.idBaire,
    ⟨fun ps ↦ {q : ℕ → ℕ | Filter.Tendsto ps Filter.atTop (𝓝 q)}⟩⟩ := by rfl

/-- The input representation of `limProblem` is `Representation.idBaire.seqRep`. -/
@[simp, grind =] theorem limProblem_ρX :
    limProblem.ρX = Representation.idBaire.seqRep := by rfl

/-- The output representation of `limProblem` is `Representation.idBaire`. -/
@[simp, grind =] theorem limProblem_ρY : limProblem.ρY = Representation.idBaire := by rfl

/-- A stream `q` is a valid `limProblem` output on `ps` iff `ps` converges to `q` in Baire
space. -/
@[simp, grind =] theorem mem_limProblem_toMultifunction_iff {ps : ℕ → ℕ → ℕ} {q : ℕ → ℕ} :
    q ∈ limProblem.toMultifunction ps ↔ Filter.Tendsto ps Filter.atTop (𝓝 q) := Iff.rfl

/-- Coordinatewise stabilization criterion for `limProblem`: a sequence $(p_k)_{k \in \mathbb{N}}$
converges to $q$ in Baire space if and only if every coordinate stabilizes eventually. -/
theorem mem_limProblem_toMultifunction_iff_forall_exists {ps : ℕ → ℕ → ℕ} {q : ℕ → ℕ} :
    q ∈ limProblem.toMultifunction ps ↔ ∀ n : ℕ, ∃ N : ℕ, ∀ k ≥ N, ps k n = q n := by
  rw [mem_limProblem_toMultifunction_iff, tendsto_pi_nhds]
  exact forall_congr' fun _ ↦ by rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]

/-- The domain of `limProblem` consists of all convergent sequences of Baire-space streams. -/
theorem limProblem_dom :
    limProblem.dom = {ps : ℕ → ℕ → ℕ | ∃ q : ℕ → ℕ, Filter.Tendsto ps Filter.atTop (𝓝 q)} := by
  ext ps; rw [Problem.dom_eq, Multifunction.mem_dom_iff]; rfl

end CanonicalProblems

/-! ### Parallelization equivalence of `llpoProblem` and `wklProblem` -/

section ParallelizeLlpoWkl

private def llpoTreeBound (i : ℕ) : ℕ :=
  let L := (binaryWordEquiv i).length
  Nat.pair L (2 * L + 1) + 1

private def llpoTreeCell (w : List ℕ) (τ : List Bool) (k m : ℕ) : Bool :=
  match τ[k]? with
  | some false => decide (w[Nat.pair k (2 * m)]? = some 0)
  | some true => decide (w[Nat.pair k (2 * m + 1)]? = some 0)
  | none => true

private def llpoTreeVal (w : List ℕ) (i : ℕ) : ℕ :=
  let τ := binaryWordEquiv i
  ((List.range τ.length).all fun k ↦
    (List.range τ.length).all fun m ↦ llpoTreeCell w τ k m).toNat

private lemma primrec_llpoTreeBound : Primrec llpoTreeBound := by
  have hL := Primrec.list_length.comp primrec_binaryWordEquiv
  exact Primrec.succ.comp (Primrec₂.natPair.comp hL (Primrec.nat_double_succ.comp hL))

private lemma primrec_llpoTreeVal : Primrec₂ llpoTreeVal := by
  have hL : Primrec fun wi : List ℕ × ℕ ↦ (binaryWordEquiv wi.2).length :=
    Primrec.list_length.comp (primrec_binaryWordEquiv.comp Primrec.snd)
  have hcell : Primrec fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦
      llpoTreeCell p.1.1.1 (binaryWordEquiv p.1.1.2) p.1.2 p.2 := by
    have hw : Primrec fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hk : Primrec fun p : ((List ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
    have hτk := Primrec.list_getElem?.comp
      (primrec_binaryWordEquiv.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) hk
    have heven := Primrec.eq.decide.comp (Primrec.list_getElem?.comp hw
      (Primrec₂.natPair.comp hk (Primrec.nat_double.comp Primrec.snd))) (Primrec.const (some 0))
    have hodd := Primrec.eq.decide.comp (Primrec.list_getElem?.comp hw
      (Primrec₂.natPair.comp hk (Primrec.nat_double_succ.comp Primrec.snd)))
      (Primrec.const (some 0))
    refine (Primrec.option_casesOn hτk (Primrec.const true)
      (Primrec.cond Primrec.snd (hodd.comp Primrec.fst) (heven.comp Primrec.fst)).to₂).of_eq
      fun p ↦ ?_
    dsimp only [llpoTreeCell]
    rcases (binaryWordEquiv p.1.1.2)[p.1.2]? with _ | (_ | _) <;> simp [two_mul]
  have hinner := primrec_list_all (α := (List ℕ × ℕ) × ℕ)
    (Primrec.list_range.comp (hL.comp Primrec.fst)) hcell.to₂
  exact (primrec_bool_toNat.comp (primrec_list_all (Primrec.list_range.comp hL) hinner.to₂)).to₂

private lemma llpoTreeVal_prefixWord_eq (p : ℕ → ℕ) (i : ℕ) :
    llpoTreeVal (prefixWord p (llpoTreeBound i)) i =
      (decide (∀ (k : ℕ) (hk : k < (binaryWordEquiv i).length) (m : ℕ),
        m < (binaryWordEquiv i).length →
        (if (binaryWordEquiv i)[k] = true then p (Nat.pair k (2 * m + 1)) = 0
         else p (Nat.pair k (2 * m)) = 0))).toNat := by
  dsimp only [llpoTreeVal]; congr 1
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine forall₄_congr fun k hk m hm ↦ ?_
  have hlen0 : Nat.pair k (2 * m) < (prefixWord p (llpoTreeBound i)).length := by
    rw [length_prefixWord]; exact Nat.lt_succ_of_le (nat_pair_le_pair (le_of_lt hk) (by omega))
  have hlen1 : Nat.pair k (2 * m + 1) < (prefixWord p (llpoTreeBound i)).length := by
    rw [length_prefixWord]; exact Nat.lt_succ_of_le (nat_pair_le_pair (le_of_lt hk) (by omega))
  dsimp only [llpoTreeCell]; rw [List.getElem?_eq_getElem hk]
  cases (binaryWordEquiv i)[k] <;>
    simp [List.getElem?_eq_getElem hlen0, List.getElem?_eq_getElem hlen1]

/-- Countably parallelized Lesser Limited Omniscience reduces strongly to Weak König's Lemma:
$\widehat{\mathrm{LLPO}} \le_{\mathrm{sW}} \mathrm{WKL}$. -/
theorem strongWeihrauchReducible_parallelize_llpo_wkl :
    StrongWeihrauchReducible llpoProblem.infParallel wklProblem := by
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ Part.some fun i ↦ llpoTreeVal (prefixWord p (llpoTreeBound i)) i
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := fun r ↦ Part.some fun idx ↦ r idx.unpair.1
  have hcH :=
    isType2Computable_of_bounded_prefix primrec_llpoTreeBound.to_comp primrec_llpoTreeVal.to_comp
  have hcK := isType2Computable_precomp (Computable.fst.comp Computable.unpair)
  refine strongWeihrauchReducible_iff_pointwise.mpr ⟨H, K, hcH, hcK, fun p ps hps ⟨bs₀, hbs₀⟩ ↦ ?_⟩
  have hps_eq : ∀ k, ps k = untupleStream p k := fun k ↦ by
    simpa [← untupleStream_eq_unpairSeq] using (Representation.mem_seqRep_iff.mp hps) k
  let hp : ℕ → ℕ := fun i ↦ llpoTreeVal (prefixWord p (llpoTreeBound i)) i
  have hhp_le : ∀ i : ℕ, hp i ≤ 1 := fun i ↦ by
    dsimp only [hp, llpoTreeVal]
    cases ((List.range (binaryWordEquiv i).length).all fun k ↦
      (List.range (binaryWordEquiv i).length).all fun m ↦
        llpoTreeCell (prefixWord p (llpoTreeBound i)) (binaryWordEquiv i) k m) <;> decide
  let c : ℕ → Bool := fun i ↦ decide (hp i = 1)
  have hc_mem : c ∈ wklProblem.ρX hp := by
    rw [wklProblem_ρX, Representation.mem_cantor_iff]; exact ⟨hhp_le, rfl⟩
  have htree_mem : ∀ τ : List Bool, τ ∈ treeOfCantor c ↔
      ∀ (k : ℕ) (hk : k < τ.length) (m : ℕ), m < τ.length →
        (if τ[k] = true then ps k (2 * m + 1) = 0 else ps k (2 * m) = 0) := by
    intro τ; rw [mem_treeOfCantor_iff]; dsimp only [c, hp]
    rw [decide_eq_true_eq, llpoTreeVal_prefixWord_eq p (binaryWordEquiv.symm τ)]
    simp only [Equiv.apply_symm_apply]
    have htoNat : ∀ b : Bool, (b.toNat = 1 ↔ b = true) := fun b ↦ by cases b <;> simp
    rw [htoNat, decide_eq_true_eq]
    exact forall₄_congr fun k _ _ _ ↦ by simp [hps_eq k]
  have hbin : IsBinaryTree (treeOfCantor c) := isBinaryTree_iff.mpr fun u v huv hv ↦ by
    rw [htree_mem] at hv ⊢; intro k hk m hm
    simpa [huv.getElem hk] using hv k (lt_of_lt_of_le hk huv.length_le) m
      (lt_of_lt_of_le hm huv.length_le)
  have hbs₀_rel : ∀ k, bs₀ k ∈ llpoProblem.toMultifunction (ps k) := hbs₀
  have hbs₀_path : bs₀ ∈ infinitePaths (treeOfCantor c) := by
    rw [mem_infinitePaths_iff]; intro n; rw [htree_mem]; intro k _ m _
    simp only [List.getElem_ofFn]; have hbk := hbs₀_rel k
    cases hb : bs₀ k <;> rw [hb] at hbk
    · simp [(false_mem_llpoProblem_toMultifunction_iff.mp hbk).2 m]
    · simp [(true_mem_llpoProblem_toMultifunction_iff.mp hbk).2 m]
  have hinf : (treeOfCantor c).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ List.ofFn fun i : Fin n ↦ bs₀ i)
      (fun _ _ hmn ↦ by simpa using congrArg List.length hmn) (mem_infinitePaths_iff.mp hbs₀_path)
  refine ⟨hp, Part.mem_some hp, c, hc_mem,
    ⟨bs₀, mem_wklProblem_toMultifunction_iff.mpr ⟨hbin, hinf, hbs₀_path⟩⟩, fun r X hXr hXc ↦ ?_⟩
  rw [wklProblem_ρY, Representation.mem_cantor_iff] at hXr
  obtain ⟨hr_le, rfl⟩ := hXr
  obtain ⟨-, -, hXpath⟩ := mem_wklProblem_toMultifunction_iff.mp hXc
  refine ⟨fun idx ↦ r idx.unpair.1, Part.mem_some _, fun k ↦ decide (r k = 1), ?_, ?_⟩
  · rw [Problem.infParallel_ρY, Representation.mem_seqRep_iff]; intro k
    have hrk := hr_le k
    rcases hr_val : r k with _ | _ | n <;> [simp [hr_val]; simp [hr_val]; omega]
  · intro k
    have hpk_dom : IsAtMostOneNonzero (ps k) := by
      have hbk := hbs₀_rel k
      cases hb : bs₀ k <;> rw [hb] at hbk <;>
        [exact (false_mem_llpoProblem_toMultifunction_iff.mp hbk).1;
          exact (true_mem_llpoProblem_toMultifunction_iff.mp hbk).1]
    have hstep : ∀ m : ℕ,
        if decide (r k = 1) = true then ps k (2 * m + 1) = 0 else ps k (2 * m) = 0 := fun m ↦ by
      have hN := (mem_infinitePaths_iff.mp hXpath) (max k m + 1)
      have hkN : k < (List.ofFn fun i : Fin (max k m + 1) ↦ decide (r i = 1)).length := by
        rw [List.length_ofFn]; omega
      have hmN : m < (List.ofFn fun i : Fin (max k m + 1) ↦ decide (r i = 1)).length := by
        rw [List.length_ofFn]; omega
      have hspec := (htree_mem _).mp hN k hkN m hmN
      rwa [List.getElem_ofFn] at hspec
    dsimp only; cases hbit : decide (r k = 1)
    · exact false_mem_llpoProblem_toMultifunction_iff.mpr
        ⟨hpk_dom, fun m ↦ by simpa [hbit] using hstep m⟩
    · exact true_mem_llpoProblem_toMultifunction_iff.mpr
        ⟨hpk_dom, fun m ↦ by simpa [hbit] using hstep m⟩

private def hasExtAtDepth (w : List ℕ) (σ : List Bool) (b : Bool) (d : ℕ) : Bool :=
  (allBinaryWords d).any fun u ↦ decide (w[binaryWordEquiv.symm (σ ++ [b] ++ u)]? = some 1)

private def wklToLlpoBound (idx : ℕ) : ℕ :=
  powTwo ((binaryWordEquiv idx.unpair.1).length + idx.unpair.2.div2 + 2)

private def wklToLlpoVal (w : List ℕ) (idx : ℕ) : ℕ :=
  let σ := binaryWordEquiv idx.unpair.1
  let d := idx.unpair.2.div2
  (((List.range d).all fun j ↦ hasExtAtDepth w σ false j && hasExtAtDepth w σ true j) &&
    (bif idx.unpair.2.bodd then hasExtAtDepth w σ false d && !hasExtAtDepth w σ true d
     else !hasExtAtDepth w σ false d)).toNat

private lemma primrec_hasExtAtDepth :
    Primrec fun p : ((List ℕ × List Bool) × Bool) × ℕ ↦
      hasExtAtDepth p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hw : Primrec fun q : (((List ℕ × List Bool) × Bool) × ℕ) × List Bool ↦ q.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hσ : Primrec fun q : (((List ℕ × List Bool) × Bool) × ℕ) × List Bool ↦ q.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun q : (((List ℕ × List Bool) × Bool) × ℕ) × List Bool ↦ q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcode := primrec_binaryWordEquiv_symm.comp
    (Primrec.list_append.comp (Primrec.list_concat.comp hσ hb) Primrec.snd)
  exact primrec_list_any (primrec_allBinaryWords.comp Primrec.snd)
    (Primrec.eq.decide.comp (Primrec.list_getElem?.comp hw hcode) (Primrec.const (some 1))).to₂

private lemma primrec_wklToLlpoBound : Primrec wklToLlpoBound :=
  primrec_powTwo.comp (Primrec.succ.comp (Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.list_length.comp (primrec_binaryWordEquiv.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.nat_div2.comp (Primrec.snd.comp Primrec.unpair)))))

private lemma primrec_wklToLlpoVal : Primrec₂ wklToLlpoVal := by
  have hσ : Primrec fun p : List ℕ × ℕ ↦ binaryWordEquiv p.2.unpair.1 :=
    primrec_binaryWordEquiv.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hd : Primrec fun p : List ℕ × ℕ ↦ p.2.unpair.2.div2 :=
    Primrec.nat_div2.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hb : Primrec fun p : List ℕ × ℕ ↦ p.2.unpair.2.bodd :=
    Primrec.nat_bodd.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hext (b : Bool) : Primrec fun q : (List ℕ × ℕ) × ℕ ↦
      hasExtAtDepth q.1.1 (binaryWordEquiv q.1.2.unpair.1) b q.2 :=
    primrec_hasExtAtDepth.comp
      ((((Primrec.fst.comp Primrec.fst).pair (hσ.comp Primrec.fst)).pair
        (Primrec.const b)).pair Primrec.snd)
  have hprev := primrec_list_all (Primrec.list_range.comp hd)
    (Primrec.and.comp (hext false) (hext true)).to₂
  have hcurF := (hext false).comp (Primrec.id.pair hd)
  have hcurT := (hext true).comp (Primrec.id.pair hd)
  have hcond := Primrec.cond hb
    (Primrec.and.comp hcurF (Primrec.not.comp hcurT)) (Primrec.not.comp hcurF)
  exact ((primrec_bool_toNat.comp (Primrec.and.comp hprev hcond)).of_eq fun _ ↦ rfl).to₂

private def treeExtBool (c : ℕ → Bool) (b : Bool) (k d : ℕ) : Bool :=
  (allBinaryWords d).any fun u ↦ c (binaryWordEquiv.symm (binaryWordEquiv k ++ [b] ++ u))

private lemma hasExtAtDepth_prefixWord_eq {p : ℕ → ℕ} {c : ℕ → Bool}
    (hc : c = fun i ↦ decide (p i = 1)) (k : ℕ) (b : Bool) (d N : ℕ)
    (hN : powTwo ((binaryWordEquiv k).length + d + 2) ≤ N) :
    hasExtAtDepth (prefixWord p N) (binaryWordEquiv k) b d = treeExtBool c b k d := by
  dsimp only [hasExtAtDepth, treeExtBool]
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ Bool.eq_iff_iff.mp ?_
  have hlen_tot : (binaryWordEquiv k ++ [b] ++ u).length + 1 =
      (binaryWordEquiv k).length + d + 2 := by simp [mem_allBinaryWords_iff.mp hu]; omega
  have hlt : binaryWordEquiv.symm (binaryWordEquiv k ++ [b] ++ u) < N :=
    lt_of_lt_of_le (hlen_tot ▸ binaryWordEquiv_symm_lt_powTwo (binaryWordEquiv k ++ [b] ++ u)) hN
  have hlt_pw : binaryWordEquiv.symm (binaryWordEquiv k ++ [b] ++ u) <
      (prefixWord p N).length := by rwa [length_prefixWord]
  rw [List.getElem?_eq_getElem hlt_pw, getElem_prefixWord, hc]; simp

private def pathPrefixStep (u : List ℕ) : List Bool → Option (List Bool) :=
  fun acc ↦ (u[Nat.pair (binaryWordEquiv.symm acc) 0]?).map fun v ↦ acc ++ [decide (v = 1)]

private def pathPrefixWord (u : List ℕ) : ℕ → Option (List Bool)
  | 0 => some []
  | n + 1 => (pathPrefixWord u n).bind (pathPrefixStep u)

private def wklPostStep (u : List ℕ) (n : ℕ) : Option ℕ :=
  (pathPrefixWord u n).bind fun acc ↦ u[Nat.pair (binaryWordEquiv.symm acc) 0]?

private lemma primrec_wklPostStep : Primrec₂ wklPostStep := by
  have hidx : Primrec fun p : List ℕ × List Bool ↦ Nat.pair (binaryWordEquiv.symm p.2) 0 :=
    Primrec₂.natPair.comp (primrec_binaryWordEquiv_symm.comp Primrec.snd) (Primrec.const 0)
  have hstep : Primrec fun p : List ℕ × List Bool ↦ pathPrefixStep p.1 p.2 :=
    Primrec.option_map (Primrec.list_getElem?.comp Primrec.fst hidx)
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.eq.decide.comp Primrec.snd (Primrec.const 1))).to₂
  have hbind : Primrec fun p : List ℕ × (ℕ × Option (List Bool)) ↦
      p.2.2.bind (pathPrefixStep p.1) :=
    Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (hstep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have hpath : Primrec₂ pathPrefixWord :=
    (Primrec.nat_rec (Primrec.const (some [])) hbind.to₂).of_eq fun _ n ↦ by
      induction n with | zero => rfl | succ _ ih => simp [pathPrefixWord, ih]
  have hidx2 : Primrec fun p : (List ℕ × ℕ) × List Bool ↦ Nat.pair (binaryWordEquiv.symm p.2) 0 :=
    Primrec₂.natPair.comp (primrec_binaryWordEquiv_symm.comp Primrec.snd) (Primrec.const 0)
  exact (Primrec.option_bind hpath
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) hidx2).to₂).to₂

private lemma pathPrefixWord_mono {u v : List ℕ} (huv : u <+: v) :
    ∀ {n : ℕ} {acc : List Bool}, pathPrefixWord u n = some acc → pathPrefixWord v n = some acc
  | 0, _, h => h
  | _ + 1, _, h => by
    dsimp only [pathPrefixWord] at h ⊢
    obtain ⟨prev, hprev, hstep⟩ := Option.bind_eq_some_iff.mp h
    rw [pathPrefixWord_mono huv hprev]
    dsimp only [Option.bind, pathPrefixStep] at hstep ⊢
    obtain ⟨_, hval, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact Option.map_eq_some_iff.mpr ⟨_, IsPrefixMonotone.id.getElem?_eq_some huv hval, rfl⟩

private lemma isPrefixConsistent_wklPostStep : IsPrefixConsistent wklPostStep :=
  isPrefixConsistent_iff.mpr fun _ _ huv _ _ hb ↦ by
    dsimp only [wklPostStep] at hb ⊢
    obtain ⟨acc, hacc, hval⟩ := Option.bind_eq_some_iff.mp hb
    rw [pathPrefixWord_mono huv hacc]; exact IsPrefixMonotone.id.getElem?_eq_some huv hval

private def buildTreePrefix (y : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => buildTreePrefix y n ++ [y (binaryWordEquiv.symm (buildTreePrefix y n))]

private lemma buildTreePrefix_ofFn (y : ℕ → Bool) :
    ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ y (binaryWordEquiv.symm (buildTreePrefix y i))) =
      buildTreePrefix y n
  | 0 => rfl
  | n + 1 => by
    simp only [List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append,
      buildTreePrefix_ofFn y n, buildTreePrefix]

private lemma exists_prefixWord_pathPrefixWord (r : ℕ → ℕ)
    (y : ℕ → Bool) (hy : ∀ k, y k = decide (r (Nat.pair k 0) = 1)) :
    ∀ n : ℕ, ∃ N : ℕ, pathPrefixWord (prefixWord r N) n = some (buildTreePrefix y n)
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨N₀, hN₀⟩ := exists_prefixWord_pathPrefixWord r y hy n
    let idx := Nat.pair (binaryWordEquiv.symm (buildTreePrefix y n)) 0
    refine ⟨max N₀ (idx + 1), ?_⟩
    have hprev := pathPrefixWord_mono
      ((prefixWord_isPrefix_iff (p := r)).mpr (le_max_left N₀ (idx + 1))) hN₀
    dsimp only [pathPrefixWord]; rw [hprev]; dsimp only [Option.bind, pathPrefixStep]
    have hlt : idx < (prefixWord r (max N₀ (idx + 1))).length := by
      rw [length_prefixWord]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (le_max_right _ _)
    rw [List.getElem?_eq_getElem hlt, getElem_prefixWord]; dsimp only [idx]
    simp [buildTreePrefix, hy]

private def treeFireBool (c : ℕ → Bool) (k m : ℕ) : Bool :=
  ((List.range m.div2).all fun j ↦ treeExtBool c false k j && treeExtBool c true k j) &&
    (bif m.bodd then treeExtBool c false k m.div2 && !treeExtBool c true k m.div2
     else !treeExtBool c false k m.div2)

private lemma wklToLlpo_fire_atMostOne (c : ℕ → Bool) (k : ℕ) :
    IsAtMostOneNonzero fun m ↦ (treeFireBool c k m).toNat := by
  have to_true : ∀ m, (treeFireBool c k m).toNat ≠ 0 → treeFireBool c k m = true := fun m ↦ by
    cases treeFireBool c k m <;> simp
  have hnot_both : ∀ d (b : Bool),
      (bif b then treeExtBool c false k d && !treeExtBool c true k d
       else !treeExtBool c false k d) = true →
      ¬ (treeExtBool c false k d && treeExtBool c true k d) = true := fun _ b ↦ by
    cases b <;> simp_all
  rw [isAtMostOneNonzero_iff]; intro m₁ m₂ hm₁ hm₂
  obtain ⟨hprev₁, hcur₁⟩ := Bool.and_eq_true_iff.mp (to_true m₁ hm₁)
  obtain ⟨hprev₂, hcur₂⟩ := Bool.and_eq_true_iff.mp (to_true m₂ hm₂)
  have hd_eq : m₁.div2 = m₂.div2 := by
    rcases lt_trichotomy m₁.div2 m₂.div2 with hlt | heq | hgt
    · exact (hnot_both _ m₁.bodd hcur₁
        ((List.all_eq_true.mp hprev₂) _ (List.mem_range.mpr hlt))).elim
    · exact heq
    · exact (hnot_both _ m₂.bodd hcur₂
        ((List.all_eq_true.mp hprev₁) _ (List.mem_range.mpr hgt))).elim
  have hb_eq : m₁.bodd = m₂.bodd := by
    rw [hd_eq] at hcur₁
    cases hb₁ : m₁.bodd <;> cases hb₂ : m₂.bodd <;> rw [hb₁] at hcur₁ <;> rw [hb₂] at hcur₂ <;>
      simp_all
  have h1 := Nat.bodd_add_div2 m₁; have h2 := Nat.bodd_add_div2 m₂
  rw [hd_eq, hb_eq] at h1; omega

/-- Weak König's Lemma reduces strongly to countably parallelized Lesser Limited Omniscience:
$\mathrm{WKL} \le_{\mathrm{sW}} \widehat{\mathrm{LLPO}}$. -/
theorem strongWeihrauchReducible_wkl_parallelize_llpo :
    StrongWeihrauchReducible wklProblem llpoProblem.infParallel := by
  let H : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun p ↦ Part.some fun idx ↦ wklToLlpoVal (prefixWord p (wklToLlpoBound idx)) idx
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep wklPostStep)
  have hcH :=
    isType2Computable_of_bounded_prefix primrec_wklToLlpoBound.to_comp primrec_wklToLlpoVal.to_comp
  have hcK : IsType2Computable K := isType2Computable_iff.mpr ⟨wordMachineOfStep wklPostStep,
    computable_wordMachineOfStep primrec_wklPostStep.to_comp,
    isPrefixConsistent_wklPostStep.isPrefixMonotone_wordMachineOfStep, rfl⟩
  refine strongWeihrauchReducible_iff_pointwise.mpr ⟨H, K, hcH, hcK, fun p c hcp ⟨X₀, hX₀⟩ ↦ ?_⟩
  rw [wklProblem_ρX, Representation.mem_cantor_iff] at hcp; obtain ⟨_, hc_def⟩ := hcp
  obtain ⟨hbin, hinf, -⟩ := mem_wklProblem_toMultifunction_iff.mp hX₀
  let hp : ℕ → ℕ := fun idx ↦ wklToLlpoVal (prefixWord p (wklToLlpoBound idx)) idx
  let ps : ℕ → ℕ → ℕ := untupleStream hp
  have hps_eq : ∀ k m : ℕ, ps k m = (treeFireBool c k m).toNat := by
    intro k m; dsimp only [ps, treeFireBool]
    rw [untupleStream_apply]; dsimp only [hp, wklToLlpoVal]
    have h1 : (Nat.pair k m).unpair = (k, m) := Nat.unpair_pair k m
    rw [h1]; dsimp only; congr 1; congr 1
    · apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
      refine forall₂_congr fun j hj ↦ Bool.eq_iff_iff.mp ?_
      have hmono : Monotone powTwo := fun a b hab ↦ by
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ _ _ ih => rw [powTwo_succ]; omega
      have hle_j : powTwo ((binaryWordEquiv k).length + j + 2) ≤ wklToLlpoBound (Nat.pair k m) := by
        simpa [wklToLlpoBound, h1] using hmono (by omega)
      rw [hasExtAtDepth_prefixWord_eq hc_def k false j _ hle_j,
        hasExtAtDepth_prefixWord_eq hc_def k true j _ hle_j]
    · have hle_d : powTwo ((binaryWordEquiv k).length + m.div2 + 2) ≤
          wklToLlpoBound (Nat.pair k m) := by simp [wklToLlpoBound, h1]
      rw [hasExtAtDepth_prefixWord_eq hc_def k false m.div2 _ hle_d,
        hasExtAtDepth_prefixWord_eq hc_def k true m.div2 _ hle_d]
  have hps_dom : ∀ k : ℕ, IsAtMostOneNonzero (ps k) := fun k ↦ by
    have hfun : ps k = fun m ↦ _ := funext (hps_eq k)
    exact hfun ▸ wklToLlpo_fire_atMostOne c k
  have hps_nonempty : (llpoProblem.infParallel.toMultifunction ps).Nonempty := by
    classical
    have hex : ∀ k, (llpoProblem.toMultifunction (ps k)).Nonempty := fun k ↦ by
      rw [← Multifunction.mem_dom_iff, ← Problem.dom_eq, llpoProblem_dom]; exact hps_dom k
    choose ys₀ hys₀ using hex
    exact ⟨ys₀, hys₀⟩
  refine ⟨hp, Part.mem_some hp, ps, ?_, hps_nonempty, fun r y hyr hy_rel ↦ ?_⟩
  · rw [Problem.infParallel_ρX, Representation.mem_seqRep_iff]; intro k
    simp [ps, ← untupleStream_eq_unpairSeq]
  rw [Problem.infParallel_ρY, Representation.mem_seqRep_iff] at hyr
  have hy_and_le : ∀ k : ℕ, y k = decide (r (Nat.pair k 0) = 1) ∧ r (Nat.pair k 0) ≤ 1 := fun k ↦ by
    have hk := hyr k
    rw [llpoProblem_ρY, Representation.mem_bool_iff, ← untupleStream_eq_unpairSeq,
      untupleStream_apply] at hk
    rcases hk with ⟨hy0, hr0⟩ | ⟨hy1, hr1⟩ <;> [simp [hy0, hr0]; simp [hy1, hr1]]
  let q : ℕ → ℕ := fun n ↦ r (Nat.pair (binaryWordEquiv.symm (buildTreePrefix y n)) 0)
  have hq_mem_K : q ∈ K r := by
    rw [isPrefixConsistent_wklPostStep.mem_evalWordMachine_wordMachineOfStep_iff]; intro n
    obtain ⟨N₀, hN₀⟩ := exists_prefixWord_pathPrefixWord r y (fun k ↦ (hy_and_le k).1) n
    let idx := Nat.pair (binaryWordEquiv.symm (buildTreePrefix y n)) 0
    refine ⟨max N₀ (idx + 1), ?_⟩
    have hprev := pathPrefixWord_mono
      ((prefixWord_isPrefix_iff (p := r)).mpr (le_max_left N₀ (idx + 1))) hN₀
    dsimp only [wklPostStep]; rw [hprev]; dsimp only [Option.bind]
    have hlt : idx < (prefixWord r (max N₀ (idx + 1))).length := by
      rw [length_prefixWord]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (le_max_right _ _)
    rw [List.getElem?_eq_getElem hlt, getElem_prefixWord]
  let X : ℕ → Bool := fun n ↦ decide (q n = 1)
  have hXq : X ∈ wklProblem.ρY q := by
    rw [wklProblem_ρY, Representation.mem_cantor_iff]; exact ⟨fun _ ↦ (hy_and_le _).2, rfl⟩
  have hpres : ∀ τ : List Bool, {v ∈ treeOfCantor c | τ <+: v}.Infinite →
      {v ∈ treeOfCantor c | (τ ++ [y (binaryWordEquiv.symm τ)]) <+: v}.Infinite := by
    intro τ hτ_inf; by_contra hnot_inf
    let k := binaryWordEquiv.symm τ
    have hσk : binaryWordEquiv k = τ := binaryWordEquiv.apply_symm_apply τ
    have hother_inf : {v ∈ treeOfCantor c | (τ ++ [!y k]) <+: v}.Infinite := by
      rcases IsBinaryTree.infinite_extensions_append_false_or_true hτ_inf with hf | ht <;>
        cases hyk : y k <;> [exact (hnot_inf (hyk ▸ hf)).elim; simpa [hyk] using hf;
          simpa [hyk] using ht; exact (hnot_inf (hyk ▸ ht)).elim]
    have hE_other : ∀ d : ℕ, treeExtBool c (!y k) k d = true := fun d ↦ by
      obtain ⟨u, hu, hmem⟩ := hbin.forall_depth_exists_ext_of_infinite hother_inf d
      exact List.any_eq_true.mpr ⟨u, hu, by rwa [hσk, ← mem_treeOfCantor_iff]⟩
    obtain ⟨d_empty, hd_empty⟩ := exists_depth_no_ext_of_finite (Set.not_infinite.mp hnot_inf)
    have hex_d : ∃ d : ℕ, treeExtBool c (y k) k d = false := ⟨d_empty, Bool.eq_false_iff.mpr
      fun hany ↦ by
        obtain ⟨u, hu, hmem⟩ := List.any_eq_true.mp hany
        rw [hσk, ← mem_treeOfCantor_iff] at hmem; exact hd_empty u hu hmem⟩
    classical
    let d₀ := Nat.find hex_d
    have hd₀_false : treeExtBool c (y k) k d₀ = false := Nat.find_spec hex_d
    have hprev_all :
        ((List.range d₀).all fun j ↦ treeExtBool c false k j && treeExtBool c true k j) = true := by
      rw [List.all_eq_true]; intro j hj
      have hne := Nat.find_min hex_d (List.mem_range.mp hj)
      have h1 : treeExtBool c (y k) k j = true := by
        cases hEj : treeExtBool c (y k) k j <;> [exact (hne hEj).elim; rfl]
      have h2 := hE_other j
      cases hyk : y k <;> rw [hyk] at h1 h2 <;> simpa [h1] using h2
    have hyk_rel : y k ∈ llpoProblem.toMultifunction (ps k) := hy_rel k
    cases hyk : y k <;> rw [hyk] at hyk_rel hd₀_false
    · have heven0 := (false_mem_llpoProblem_toMultifunction_iff.mp hyk_rel).2 d₀
      have hval1 := hps_eq k (2 * d₀)
      have hbodd : (2 * d₀).bodd = false := by simp [Nat.bodd_mul]
      have hdiv : (2 * d₀).div2 = d₀ := by simp [Nat.div2_val]
      dsimp only [treeFireBool] at hval1
      simp only [hbodd, hdiv, hprev_all, hd₀_false, Bool.cond_false, Bool.not_false,
        Bool.and_self, Bool.toNat_true] at hval1; omega
    · have hodd0 := (true_mem_llpoProblem_toMultifunction_iff.mp hyk_rel).2 d₀
      have hother_d₀ : treeExtBool c false k d₀ = true := by simpa [hyk] using hE_other d₀
      have hval1 := hps_eq k (2 * d₀ + 1)
      have hbodd : (2 * d₀ + 1).bodd = true := by simp [Nat.bodd_mul]
      have hdiv : (2 * d₀ + 1).div2 = d₀ := by simp [Nat.div2_val]
      dsimp only [treeFireBool] at hval1
      simp only [hbodd, hdiv, hprev_all, hd₀_false, hother_d₀, Bool.cond_true,
        Bool.not_false, Bool.and_self, Bool.toNat_true] at hval1; omega
  have hbuild_inf : ∀ n : ℕ, {v ∈ treeOfCantor c | buildTreePrefix y n <+: v}.Infinite := fun n ↦ by
    induction n with
    | zero =>
      have heq : {v ∈ treeOfCantor c | ([] : List Bool) <+: v} = treeOfCantor c := by ext; simp
      rwa [buildTreePrefix, heq]
    | succ n ih => exact hpres (buildTreePrefix y n) ih
  have hX_path : X ∈ infinitePaths (treeOfCantor c) := mem_infinitePaths_iff.mpr fun n ↦ by
    have hX_eq : (fun i : Fin n ↦ X i) =
        fun i : Fin n ↦ y (binaryWordEquiv.symm (buildTreePrefix y i)) :=
      funext fun _ ↦ ((hy_and_le _).1).symm
    rw [hX_eq, buildTreePrefix_ofFn]; exact hbin.mem_of_infinite_extensions (hbuild_inf n)
  exact ⟨q, hq_mem_K, X, hXq, mem_wklProblem_toMultifunction_iff.mpr ⟨hbin, hinf, hX_path⟩⟩

/-- Countably parallelized Lesser Limited Omniscience is strongly Weihrauch equivalent to Weak
König's Lemma: $\widehat{\mathrm{LLPO}} \equiv_{\mathrm{sW}} \mathrm{WKL}$. -/
theorem strongWeihrauchEquiv_parallelize_llpo_wkl :
    StrongWeihrauchEquiv llpoProblem.infParallel wklProblem :=
  ⟨strongWeihrauchReducible_parallelize_llpo_wkl, strongWeihrauchReducible_wkl_parallelize_llpo⟩

/-- Countably parallelized Lesser Limited Omniscience is Weihrauch equivalent to Weak König's
Lemma: $\widehat{\mathrm{LLPO}} \equiv_{\mathrm{W}} \mathrm{WKL}$. -/
theorem weihrauchEquiv_parallelize_llpo_wkl :
    WeihrauchEquiv llpoProblem.infParallel wklProblem :=
  strongWeihrauchEquiv_parallelize_llpo_wkl.weihrauchEquiv

/-- The Weihrauch degree of `llpoProblem.infParallel` equals `wklProblem.degree`. -/
@[simp] theorem parallelize_llpoProblem_degree :
    llpoProblem.infParallel.degree = wklProblem.degree :=
  Problem.degree_eq_degree_iff.mpr weihrauchEquiv_parallelize_llpo_wkl

/-- In `WeihrauchDegree`, the parallelization closure of `llpoProblem.degree` equals
`wklProblem.degree`. -/
theorem parallelizeClosure_llpoProblem_degree :
    parallelizeClosure llpoProblem.degree = wklProblem.degree := by
  rw [parallelizeClosure_degree, Problem.degree_eq_degree_iff]
  exact weihrauchEquiv_parallelize_llpo_wkl

end ParallelizeLlpoWkl

end Computability
