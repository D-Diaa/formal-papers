module

public import PaperLib.Combinatorics.BooleanFunction.CertificateComplexity
public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting

/-!
# Boolean Discrete Derivatives and Sensitive Block Hypergraph Duality

This module extends `PaperLib.Combinatorics.BooleanFunction.CertificateComplexity` with
complement characterizations of certificates, first- and second-order discrete Boolean derivatives,
and the hypergraph transversal and matching characterization of pointwise certificate complexity and
block sensitivity on finite Boolean hypercubes:

1. **Complement and sensitive-coordinate certificate laws**:
   `BooleanFunction.isCertificate_compl_iff` and
   `BooleanFunction.mem_isCertificate_of_mem_sensitiveCoords`.
2. **First- and second-order discrete Boolean derivatives**:
   `BooleanFunction.boolDeriv` ($D_i f(x) = f(x) \oplus f(x^{\oplus i})$) and
   `BooleanFunction.boolMixedDeriv` ($D_j D_i f(x)$), symmetry $D_j D_i f = D_i D_j f$, repeated
   vanishing $D_i D_i f = \mathrm{false}$, bridges to `BooleanFunction.sensitiveCoords` and
   `BooleanFunction.insensitiveCoords`, and complement-certificate criteria on singletons and pairs
   (`BooleanFunction.isCertificate_compl_singleton_of_boolDeriv_eq_false`,
   `BooleanFunction.isCertificate_compl_pair_of_boolMixedDeriv_eq_false`).
3. **Sensitive block hypergraphs and transversal/matching duality (Ben-David–Hatami–Tal 2017)**:
   `BooleanFunction.sensitiveBlocks` ($\mathcal{B}(f, x)$) and
   `BooleanFunction.minimalSensitiveBlocks` ($\mathcal{B}_{\min}(f, x)$), equivalence between
   certificates and transversals
   (`BooleanFunction.isCertificate_iff_isTransversal_sensitiveBlocks`,
   `BooleanFunction.isTransversal_sensitiveBlocks_iff_minimalSensitiveBlocks`), and the hypergraph
   invariant identities
   $C(f, x) = \tau(\mathcal{B}(f, x)) = \tau(\mathcal{B}_{\min}(f, x))$ and
   $\mathrm{bs}(f, x) = \nu(\mathcal{H}_{\mathrm{sens}}(f, x))$.
4. **Pointwise evaluations and `Fin 2` witnesses**: exact pointwise certificate complexity for
   `BooleanFunction.parity` and `BooleanFunction.orBool` (including $C(\mathrm{OR}_\iota, x) = 1$
   when $\mathrm{OR}_\iota(x) = \mathrm{true}$), strict sensitivity-certificate separation,
   derivative-sharpness, and strict minimal-block witnesses on $\mathrm{Fin}\,2 \to \mathrm{Bool}$.

## Main declarations

- `BooleanFunction.isCertificate_compl_iff`,
  `BooleanFunction.mem_isCertificate_of_mem_sensitiveCoords`: complement and sensitive-coordinate
  criteria for `BooleanFunction.IsCertificate`.
- `BooleanFunction.boolDeriv`, `BooleanFunction.boolMixedDeriv`,
  `BooleanFunction.boolMixedDeriv_comm`, `BooleanFunction.boolMixedDeriv_self`,
  `BooleanFunction.isCertificate_compl_singleton_of_boolDeriv_eq_false`,
  `BooleanFunction.isCertificate_compl_pair_of_boolMixedDeriv_eq_false`: first- and second-order
  discrete Boolean derivatives and complement-certificate criteria.
- `BooleanFunction.sensitiveBlocks`, `BooleanFunction.minimalSensitiveBlocks`,
  `BooleanFunction.isCertificate_iff_isTransversal_sensitiveBlocks`,
  `BooleanFunction.isTransversal_sensitiveBlocks_iff_minimalSensitiveBlocks`,
  `BooleanFunction.pointwiseCertificateComplexity_eq_transversalNum`,
  `BooleanFunction.pointwiseCertificateComplexity_eq_vertexCoverNum`,
  `BooleanFunction.pointwiseCertificateComplexity_eq_transversalNum_minimal`,
  `BooleanFunction.pointwiseBlockSensitivity_eq_matchingNum`: sensitive block hypergraphs and
  transversal/matching duality.
- `BooleanFunction.pointwiseCertificateComplexity_parity`,
  `BooleanFunction.pointwiseCertificateComplexity_orBool_false`,
  `BooleanFunction.pointwiseCertificateComplexity_orBool_of_eq_true`,
  `BooleanFunction.exists_pointwiseSensitivity_lt_pointwiseCertificateComplexity_fin_two`,
  `BooleanFunction.exists_boolDeriv_witnesses_fin_two`,
  `BooleanFunction.minimalSensitiveBlocks_ssubset_sensitiveBlocks_orBool_false_fin_two`:
  exact pointwise evaluations and concrete `Fin 2` witnesses.
-/

public section

namespace BooleanFunction

open PaperLib.BooleanFunction

/-! ### Complement Certificates and Sensitive-Coordinate Membership -/

section CertificateComplAndCoords

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}

private lemma flipBlock_filter_ne_eq (x y : ι → Bool) :
    flipBlock (Finset.univ.filter (fun i ↦ y i ≠ x i)) x = y := by
  ext i
  by_cases h : y i = x i
  · simp [h]
  · have hy : y i = !x i := by cases hxi : x i <;> cases hyi : y i <;> simp_all
    simp [hy]

/-- Complement characterization of certificates: $S^c$ is a certificate for $f$ at $x$ if and only
if flipping any subset $B \subseteq S$ of coordinates leaves $f(x)$ unchanged. -/
lemma isCertificate_compl_iff {f : (ι → Bool) → α} {x : ι → Bool} {S : Finset ι} :
    IsCertificate f x Sᶜ ↔ ∀ B : Finset ι, B ⊆ S → f (flipBlock B x) = f x := by
  refine ⟨fun hS B hBS ↦ hS (flipBlock B x) fun i hi ↦ ?_, fun h y hy ↦ ?_⟩
  · have hiS : i ∉ S := Finset.mem_compl.mp hi
    exact flipBlock_of_notMem x fun hiB ↦ hiS (hBS hiB)
  · let B : Finset ι := Finset.univ.filter (fun i ↦ y i ≠ x i)
    have hBS : B ⊆ S := by
      intro i hi
      by_contra hiS
      exact (Finset.mem_filter.mp hi).2 (hy i (Finset.mem_compl.mpr hiS))
    exact (flipBlock_filter_ne_eq x y).symm ▸ h B hBS

/-- Every sensitive coordinate of $f$ at $x$ must belong to every certificate $S$ for $f$ at $x$.
-/
lemma mem_isCertificate_of_mem_sensitiveCoords {f : (ι → Bool) → α} [DecidableEq α]
    {x : ι → Bool} {S : Finset ι} (hS : IsCertificate f x S) {i : ι}
    (hi : i ∈ sensitiveCoords f x) : i ∈ S := by
  by_contra hiS
  have hne : f x ≠ f (flipCoord i x) := mem_sensitiveCoords_iff.mp hi
  have heq : f (flipCoord i x) = f x := hS (flipCoord i x) fun j hj ↦
    flipCoord_of_ne x (fun hji ↦ hiS (hji ▸ hj))
  exact hne heq.symm

end CertificateComplAndCoords

/-! ### First- and Second-Order Boolean Discrete Derivatives -/

section BoolDeriv

variable {ι : Type*} [DecidableEq ι]

/-- The first-order Boolean discrete derivative $D_i f(x) := f(x) \oplus f(x^{\oplus i})$ of
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ along coordinate $i \in \iota$. -/
@[expose] def boolDeriv (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) : Bool :=
  f x != f (flipCoord i x)

/-- Definitional unfolding of `BooleanFunction.boolDeriv`. -/
lemma boolDeriv_def (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) :
    boolDeriv f i x = (f x != f (flipCoord i x)) :=
  rfl

/-- `BooleanFunction.boolDeriv` evaluates to `true` if and only if
$f(x) \ne f(x^{\oplus i})$. -/
lemma boolDeriv_eq_true_iff {f : (ι → Bool) → Bool} {i : ι} {x : ι → Bool} :
    boolDeriv f i x = true ↔ f x ≠ f (flipCoord i x) := by
  rw [boolDeriv_def, bne_iff_ne]

/-- `BooleanFunction.boolDeriv` evaluates to `false` if and only if
$f(x) = f(x^{\oplus i})$. -/
lemma boolDeriv_eq_false_iff {f : (ι → Bool) → Bool} {i : ι} {x : ι → Bool} :
    boolDeriv f i x = false ↔ f x = f (flipCoord i x) := by
  rw [boolDeriv_def, bne_eq_false_iff_eq]

/-- Flipping coordinate $i$ preserves the $i$-th Boolean derivative $D_i f$:
$D_i f(x^{\oplus i}) = D_i f(x)$. -/
@[simp, grind =]
lemma boolDeriv_flipCoord_self (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) :
    boolDeriv f i (flipCoord i x) = boolDeriv f i x := by
  simp only [boolDeriv_def, flipCoord_flipCoord]
  cases f x <;> cases f (flipCoord i x) <;> rfl

/-- The second-order mixed Boolean discrete derivative $D_j D_i f(x)$ of
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ along coordinates $i, j \in \iota$. -/
@[expose] def boolMixedDeriv (f : (ι → Bool) → Bool) (i j : ι) (x : ι → Bool) : Bool :=
  boolDeriv (boolDeriv f i) j x

/-- Definitional unfolding of `BooleanFunction.boolMixedDeriv`. -/
lemma boolMixedDeriv_def (f : (ι → Bool) → Bool) (i j : ι) (x : ι → Bool) :
    boolMixedDeriv f i j x = boolDeriv (boolDeriv f i) j x :=
  rfl

private lemma flipCoord_comm (i j : ι) (x : ι → Bool) :
    flipCoord i (flipCoord j x) = flipCoord j (flipCoord i x) := by
  ext k
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj; simp
  · subst hki; simp [flipCoord_of_ne _ hkj]
  · subst hkj; simp [flipCoord_of_ne _ hki]
  · simp [flipCoord_of_ne _ hki, flipCoord_of_ne _ hkj]

/-- Mixed Boolean discrete derivatives commute: $D_j D_i f(x) = D_i D_j f(x)$. -/
lemma boolMixedDeriv_comm (f : (ι → Bool) → Bool) (i j : ι) (x : ι → Bool) :
    boolMixedDeriv f i j x = boolMixedDeriv f j i x := by
  simp only [boolMixedDeriv_def, boolDeriv_def, flipCoord_comm i j x]
  cases f x <;> cases f (flipCoord i x) <;> cases f (flipCoord j x) <;>
    cases f (flipCoord j (flipCoord i x)) <;> rfl

/-- Repeated Boolean discrete derivatives along the same coordinate vanish identically:
$D_i D_i f(x) = \mathrm{false}$. -/
@[simp, grind =]
lemma boolMixedDeriv_self (f : (ι → Bool) → Bool) (i : ι) (x : ι → Bool) :
    boolMixedDeriv f i i x = false := by
  rw [boolMixedDeriv_def, boolDeriv_def, boolDeriv_flipCoord_self, bne_self_eq_false]

end BoolDeriv

section BoolDerivFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a finite index type, $D_i f(x) = \mathrm{true}$ if and only if $i$ is a sensitive
coordinate of $f$ at $x$. -/
lemma boolDeriv_eq_true_iff_mem_sensitiveCoords {f : (ι → Bool) → Bool} {i : ι} {x : ι → Bool} :
    boolDeriv f i x = true ↔ i ∈ sensitiveCoords f x := by
  rw [boolDeriv_eq_true_iff, mem_sensitiveCoords_iff]

/-- On a finite index type, $D_i f(x) = \mathrm{false}$ if and only if $i$ is an insensitive
coordinate of $f$ at $x$. -/
lemma boolDeriv_eq_false_iff_mem_insensitiveCoords {f : (ι → Bool) → Bool} {i : ι}
    {x : ι → Bool} :
    boolDeriv f i x = false ↔ i ∈ insensitiveCoords f x := by
  rw [boolDeriv_eq_false_iff, mem_insensitiveCoords_iff]

/-- If $D_i f(x) = \mathrm{false}$, then $\{i\}^c$ is a certificate for $f$ at $x$. -/
lemma isCertificate_compl_singleton_of_boolDeriv_eq_false {f : (ι → Bool) → Bool} {i : ι}
    {x : ι → Bool} (h : boolDeriv f i x = false) :
    IsCertificate f x ({i}ᶜ) := by
  rw [isCertificate_compl_iff]
  intro B hB
  rcases Finset.subset_singleton_iff.mp hB with rfl | rfl
  · simp
  · rw [flipBlock_singleton_eq_flipCoord]
    exact (boolDeriv_eq_false_iff.mp h).symm

/-- If the first derivatives $D_i f(x)$, $D_j f(x)$ and the second mixed derivative
$D_j D_i f(x)$ all vanish, then $\{i, j\}^c$ is a certificate for $f$ at $x$. -/
lemma isCertificate_compl_pair_of_boolMixedDeriv_eq_false {f : (ι → Bool) → Bool} {i j : ι}
    {x : ι → Bool} (hi : boolDeriv f i x = false) (hj : boolDeriv f j x = false)
    (hij : boolMixedDeriv f i j x = false) :
    IsCertificate f x ({i, j}ᶜ) := by
  rw [isCertificate_compl_iff]
  intro B hB
  have hB' : B ⊆ insert i {j} := hB
  have hi_eq : f (flipCoord i x) = f x := (boolDeriv_eq_false_iff.mp hi).symm
  have hj_eq : f (flipCoord j x) = f x := (boolDeriv_eq_false_iff.mp hj).symm
  have hdi_j : boolDeriv f i (flipCoord j x) = false := by
    rw [boolMixedDeriv_def, boolDeriv_eq_false_iff] at hij
    rw [← hij, hi]
  have hij_eq : f (flipCoord i (flipCoord j x)) = f x :=
    (boolDeriv_eq_false_iff.mp hdi_j).symm.trans hj_eq
  by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B
  · by_cases hij_ne : i = j
    · subst hij_ne
      have hBeq : B = {i} := Finset.Subset.antisymm (by simpa using hB')
        (Finset.singleton_subset_iff.mpr hiB)
      rw [hBeq, flipBlock_singleton_eq_flipCoord, hi_eq]
    · have hBeq : B = {i, j} := Finset.Subset.antisymm hB'
        (Finset.insert_subset hiB (Finset.singleton_subset_iff.mpr hjB))
      have hflip : flipBlock {i, j} x = flipCoord i (flipCoord j x) := by
        ext k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki; exact absurd hkj hij_ne
        · subst hki; simp [flipCoord_of_ne _ hkj]
        · subst hkj; simp [flipCoord_of_ne _ hki]
        · simp [hki, hkj, flipCoord_of_ne _ hki, flipCoord_of_ne _ hkj]
      rw [hBeq, hflip, hij_eq]
  · have hBeq : B = {i} := by
      ext k
      refine ⟨fun hk ↦ ?_, fun hk ↦ (Finset.mem_singleton.mp hk) ▸ hiB⟩
      rcases Finset.mem_insert.mp (hB' hk) with rfl | hkj
      · exact Finset.mem_singleton_self k
      · exact absurd ((Finset.mem_singleton.mp hkj) ▸ hk) hjB
    rw [hBeq, flipBlock_singleton_eq_flipCoord, hi_eq]
  · have hBeq : B = {j} := by
      ext k
      refine ⟨fun hk ↦ ?_, fun hk ↦ (Finset.mem_singleton.mp hk) ▸ hjB⟩
      rcases Finset.mem_insert.mp (hB' hk) with rfl | hkj
      · exact absurd hk hiB
      · exact hkj
    rw [hBeq, flipBlock_singleton_eq_flipCoord, hj_eq]
  · have hBeq : B = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ by
      rcases Finset.mem_insert.mp (hB' hk) with rfl | hkj
      · exact hiB hk
      · exact hjB ((Finset.mem_singleton.mp hkj) ▸ hk)
    rw [hBeq, flipBlock_empty]

end BoolDerivFinite

/-! ### Sensitive Block Hypergraphs and Transversal/Matching Duality -/

section SensitiveBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]

/-- The finite hypergraph $\mathcal{B}(f, x) := \{B \subseteq \iota \mid f(x^B) \ne f(x)\}$ of
blocks sensitive for $f : (\iota \to \mathrm{Bool}) \to \alpha$ at input $x$. -/
@[expose] def sensitiveBlocks (f : (ι → Bool) → α) (x : ι → Bool) : Finset (Finset ι) :=
  Finset.univ.filter (fun B ↦ f (flipBlock B x) ≠ f x)

/-- Definitional unfolding of `BooleanFunction.sensitiveBlocks`. -/
lemma sensitiveBlocks_def (f : (ι → Bool) → α) (x : ι → Bool) :
    sensitiveBlocks f x = Finset.univ.filter (fun B ↦ f (flipBlock B x) ≠ f x) :=
  rfl

/-- A block $B \subseteq \iota$ belongs to `BooleanFunction.sensitiveBlocks` of $f$ at $x$ if and
only if $f(x^B) \ne f(x)$. -/
@[simp, grind =]
lemma mem_sensitiveBlocks_iff {f : (ι → Bool) → α} {x : ι → Bool} {B : Finset ι} :
    B ∈ sensitiveBlocks f x ↔ f (flipBlock B x) ≠ f x := by
  simp [sensitiveBlocks_def]

/-- The empty block is never sensitive at any input $x$. -/
lemma empty_notMem_sensitiveBlocks (f : (ι → Bool) → α) (x : ι → Bool) :
    ∅ ∉ sensitiveBlocks f x := by
  simp

/-- Every sensitive block of $f$ at $x$ is nonempty. -/
lemma nonempty_of_mem_sensitiveBlocks {f : (ι → Bool) → α} {x : ι → Bool} {B : Finset ι}
    (hB : B ∈ sensitiveBlocks f x) :
    B.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ empty_notMem_sensitiveBlocks f x (h ▸ hB)

/-- A singleton block $\{i\}$ belongs to `BooleanFunction.sensitiveBlocks` of $f$ at $x$ if and
only if $i \in S(f, x)$. -/
lemma singleton_mem_sensitiveBlocks_iff {f : (ι → Bool) → α} {x : ι → Bool} {i : ι} :
    {i} ∈ sensitiveBlocks f x ↔ i ∈ sensitiveCoords f x := by
  rw [mem_sensitiveBlocks_iff, flipBlock_singleton_eq_flipCoord, mem_sensitiveCoords_iff, ne_comm]

/-- The inclusion-minimal sensitive block hypergraph
$\mathcal{B}_{\min}(f, x) := \{B \in \mathcal{B}(f, x) \mid \forall B' \in \mathcal{B}(f, x),\;
B' \subseteq B \implies B' = B\}$ of $f$ at $x$. -/
@[expose] def minimalSensitiveBlocks (f : (ι → Bool) → α) (x : ι → Bool) :
    Finset (Finset ι) :=
  (sensitiveBlocks f x).filter (fun B ↦ ∀ B' ∈ sensitiveBlocks f x, B' ⊆ B → B' = B)

/-- Definitional unfolding of `BooleanFunction.minimalSensitiveBlocks`. -/
lemma minimalSensitiveBlocks_def (f : (ι → Bool) → α) (x : ι → Bool) :
    minimalSensitiveBlocks f x =
      (sensitiveBlocks f x).filter (fun B ↦ ∀ B' ∈ sensitiveBlocks f x, B' ⊆ B → B' = B) :=
  rfl

/-- Characterization of membership in `BooleanFunction.minimalSensitiveBlocks`. -/
@[grind =]
lemma mem_minimalSensitiveBlocks_iff {f : (ι → Bool) → α} {x : ι → Bool} {B : Finset ι} :
    B ∈ minimalSensitiveBlocks f x ↔
      B ∈ sensitiveBlocks f x ∧ ∀ B' ∈ sensitiveBlocks f x, B' ⊆ B → B' = B := by
  rw [minimalSensitiveBlocks_def, Finset.mem_filter]

/-- The empty block never belongs to `BooleanFunction.minimalSensitiveBlocks`. -/
lemma empty_notMem_minimalSensitiveBlocks (f : (ι → Bool) → α) (x : ι → Bool) :
    ∅ ∉ minimalSensitiveBlocks f x := fun h ↦
  empty_notMem_sensitiveBlocks f x (mem_minimalSensitiveBlocks_iff.mp h).1

/-- Every sensitive block of $f$ at $x$ contains an inclusion-minimal sensitive block. -/
lemma exists_mem_minimalSensitiveBlocks_subset {f : (ι → Bool) → α} {x : ι → Bool} {B : Finset ι}
    (hB : B ∈ sensitiveBlocks f x) :
    ∃ M ∈ minimalSensitiveBlocks f x, M ⊆ B := by
  let S : Finset (Finset ι) := (sensitiveBlocks f x).filter (· ⊆ B)
  have hSne : S.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨hB, Finset.Subset.rfl⟩⟩
  obtain ⟨M, hMS, hMmin⟩ := S.exists_min_image Finset.card hSne
  obtain ⟨hMsens, hMB⟩ := Finset.mem_filter.mp hMS
  refine ⟨M, mem_minimalSensitiveBlocks_iff.mpr ⟨hMsens, fun B' hB' hB'M ↦ ?_⟩, hMB⟩
  have hB'S : B' ∈ S := Finset.mem_filter.mpr ⟨hB', hB'M.trans hMB⟩
  exact Finset.eq_of_subset_of_card_le hB'M (hMmin B' hB'S)

/-- **Certificate–Transversal Equivalence**: a subset $S \subseteq \iota$ is a certificate for $f$
at $x$ if and only if $S$ is a transversal (hitting set) of `BooleanFunction.sensitiveBlocks` of
$f$ at $x$. -/
theorem isCertificate_iff_isTransversal_sensitiveBlocks {f : (ι → Bool) → α} {x : ι → Bool}
    {S : Finset ι} :
    IsCertificate f x S ↔ (sensitiveBlocks f x).IsTransversal S := by
  have hcomp : IsCertificate f x S ↔ IsCertificate f x (Sᶜ)ᶜ := by rw [compl_compl]
  rw [hcomp, isCertificate_compl_iff, Finset.isTransversal_iff]
  refine ⟨fun h B hB ↦ ?_, fun h B hB ↦ ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hBsub : B ⊆ Sᶜ := by
      intro i hiB
      rw [Finset.mem_compl]
      intro hiS
      exact Finset.notMem_empty i (hemp ▸ Finset.mem_inter.mpr ⟨hiS, hiB⟩)
    exact (mem_sensitiveBlocks_iff.mp hB) (h B hBsub)
  · by_contra hne
    obtain ⟨i, hi⟩ := h B (mem_sensitiveBlocks_iff.mpr hne)
    rw [Finset.mem_inter] at hi
    exact (Finset.mem_compl.mp (hB hi.2)) hi.1

/-- A subset $S \subseteq \iota$ is a transversal of `BooleanFunction.sensitiveBlocks` of $f$ at $x$
if and only if it is a transversal of `BooleanFunction.minimalSensitiveBlocks` of $f$ at $x$. -/
theorem isTransversal_sensitiveBlocks_iff_minimalSensitiveBlocks {f : (ι → Bool) → α}
    {x : ι → Bool} {S : Finset ι} :
    (sensitiveBlocks f x).IsTransversal S ↔ (minimalSensitiveBlocks f x).IsTransversal S := by
  rw [Finset.isTransversal_iff, Finset.isTransversal_iff]
  refine ⟨fun h M hM ↦ h M (mem_minimalSensitiveBlocks_iff.mp hM).1, fun h B hB ↦ ?_⟩
  obtain ⟨M, hM, hMB⟩ := exists_mem_minimalSensitiveBlocks_subset hB
  exact (h M hM).mono (Finset.inter_subset_inter Finset.Subset.rfl hMB)

/-- **Pointwise Certificate Complexity as Transversal Number**:
$C(f, x) = \tau(\mathcal{B}(f, x))$. -/
theorem pointwiseCertificateComplexity_eq_transversalNum (f : (ι → Bool) → α) (x : ι → Bool) :
    (pointwiseCertificateComplexity f x : ℕ∞) = (sensitiveBlocks f x).transversalNum := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_transversalNum_iff]
    intro T hT
    exact Nat.cast_le.mpr (pointwiseCertificateComplexity_le_of_isCertificate
      (isCertificate_iff_isTransversal_sensitiveBlocks.mpr hT))
  · obtain ⟨S, hS, hcard⟩ := exists_isCertificate_card_eq f x
    rw [← hcard]
    exact (isCertificate_iff_isTransversal_sensitiveBlocks.mp hS).transversalNum_le

/-- **Pointwise Certificate Complexity as Hypergraph Vertex-Cover Number**:
$C(f, x) = \tau(\mathcal{H}_{\mathrm{sens}}(f, x))$. -/
theorem pointwiseCertificateComplexity_eq_vertexCoverNum (f : (ι → Bool) → α) (x : ι → Bool) :
    (pointwiseCertificateComplexity f x : ℕ∞) =
      (sensitiveBlocks f x).toSimpleHypergraph.vertexCoverNum :=
  (pointwiseCertificateComplexity_eq_transversalNum f x).trans
    (Finset.transversalNum_def (sensitiveBlocks f x))

/-- **Pointwise Certificate Complexity as Minimal-Block Transversal Number**:
$C(f, x) = \tau(\mathcal{B}_{\min}(f, x))$. -/
theorem pointwiseCertificateComplexity_eq_transversalNum_minimal (f : (ι → Bool) → α)
    (x : ι → Bool) :
    (pointwiseCertificateComplexity f x : ℕ∞) = (minimalSensitiveBlocks f x).transversalNum := by
  refine (pointwiseCertificateComplexity_eq_transversalNum f x).trans (le_antisymm ?_ ?_)
  · rw [Finset.le_transversalNum_iff]
    intro T hT
    exact (isTransversal_sensitiveBlocks_iff_minimalSensitiveBlocks.mpr hT).transversalNum_le
  · rw [Finset.le_transversalNum_iff]
    intro T hT
    exact (isTransversal_sensitiveBlocks_iff_minimalSensitiveBlocks.mp hT).transversalNum_le

/-- **Pointwise Block Sensitivity as Hypergraph Matching Number**:
$\mathrm{bs}(f, x) = \nu(\mathcal{H}_{\mathrm{sens}}(f, x))$. -/
theorem pointwiseBlockSensitivity_eq_matchingNum (f : (ι → Bool) → α) (x : ι → Bool) :
    (pointwiseBlockSensitivity f x : ℕ∞) =
      (sensitiveBlocks f x).toSimpleHypergraph.matchingNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isSensitiveBlockFamily_card_eq f x
    let coeFun : Finset ι → Set ι := fun B ↦ (B : Set ι)
    let M : Set (Set ι) := coeFun '' (ℬ : Set (Finset ι))
    have hM : (sensitiveBlocks f x).toSimpleHypergraph.IsMatching M := by
      rw [Hypergraph.isMatching_iff]
      refine ⟨?_, ?_⟩
      · rintro e ⟨B, hB, rfl⟩
        rw [Finset.coe_mem_edgeSet_toSimpleHypergraph_iff, mem_sensitiveBlocks_iff]
        exact (hℬ.1 B hB).symm
      · rintro e₁ ⟨B₁, hB₁, rfl⟩ e₂ ⟨B₂, hB₂, rfl⟩ hne
        have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg coeFun h)
        exact Finset.disjoint_coe.mpr (hℬ.2 B₁ hB₁ B₂ hB₂ hBne)
    have henc : M.encard = (ℬ.card : ℕ∞) := by
      rw [Finset.coe_injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
    exact hcard ▸ henc ▸ hM.encard_le_matchingNum
  · rw [Hypergraph.matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    let coeFun : Finset ι → Set ι := fun B ↦ (B : Set ι)
    let ℬ : Finset (Finset ι) := (sensitiveBlocks f x).filter (fun B ↦ coeFun B ∈ M)
    have himg : coeFun '' (ℬ : Set (Finset ι)) = M := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, ℬ, Finset.mem_filter, coeFun]
      refine ⟨fun ⟨_, ⟨_, hBM⟩, hBe⟩ ↦ hBe ▸ hBM, fun heM ↦ ?_⟩
      obtain ⟨B, hB, rfl⟩ := (hM.1 heM : ∃ B ∈ sensitiveBlocks f x, (B : Set ι) = e)
      exact ⟨B, ⟨hB, heM⟩, rfl⟩
    have hℬ : IsSensitiveBlockFamily f x ℬ := by
      refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
      · exact (mem_sensitiveBlocks_iff.mp (Finset.mem_filter.mp hB).1).symm
      · have hB₁M : (B₁ : Set ι) ∈ M := (Finset.mem_filter.mp hB₁).2
        have hB₂M : (B₂ : Set ι) ∈ M := (Finset.mem_filter.mp hB₂).2
        have hne' : (B₁ : Set ι) ≠ (B₂ : Set ι) := Finset.coe_injective.ne hne
        exact Finset.disjoint_coe.mp (hM.2 hB₁M hB₂M hne')
    have henc : M.encard = (ℬ.card : ℕ∞) := by
      rw [← himg, Finset.coe_injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
    rw [henc]
    exact Nat.cast_le.mpr (le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily hℬ)

end SensitiveBlocks

/-! ### Pointwise Evaluations and Nontrivial `Fin 2` Witnesses -/

section EvaluationsAndWitnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At every input $x : \iota \to \mathrm{Bool}$, `BooleanFunction.parity` has pointwise certificate
complexity equal to $|\iota|$. -/
@[simp, grind =]
theorem pointwiseCertificateComplexity_parity (x : ι → Bool) :
    pointwiseCertificateComplexity (parity (ι := ι)) x = Fintype.card ι := by
  refine le_antisymm (pointwiseCertificateComplexity_le_card _ x) ?_
  simpa using pointwiseSensitivity_le_pointwiseCertificateComplexity (parity (ι := ι)) x

/-- At the all-`false` configuration, `BooleanFunction.orBool` has pointwise certificate complexity
equal to $|\iota|$. -/
@[simp]
lemma pointwiseCertificateComplexity_orBool_false :
    pointwiseCertificateComplexity (orBool (ι := ι)) (fun _ ↦ false) = Fintype.card ι := by
  refine le_antisymm (pointwiseCertificateComplexity_le_card _ _) ?_
  simpa using pointwiseSensitivity_le_pointwiseCertificateComplexity
    (orBool (ι := ι)) (fun _ ↦ false)

/-- At any configuration $x$ where `BooleanFunction.orBool` evaluates to `true`, the pointwise
certificate complexity of `BooleanFunction.orBool` equals $1$. -/
lemma pointwiseCertificateComplexity_orBool_of_eq_true {x : ι → Bool} (hx : orBool x = true) :
    pointwiseCertificateComplexity (orBool (ι := ι)) x = 1 := by
  obtain ⟨i₀, hi₀⟩ := orBool_eq_true_iff.mp hx
  have hcert : IsCertificate (orBool (ι := ι)) x {i₀} := fun y hy ↦ by
    have hyi : y i₀ = true := (hy i₀ (Finset.mem_singleton_self i₀)).trans hi₀
    exact (orBool_eq_true_of_eq_true hyi).trans hx.symm
  refine le_antisymm ?_ (le_pointwiseCertificateComplexity_iff.mpr fun S hS ↦ ?_)
  · simpa using pointwiseCertificateComplexity_le_of_isCertificate hcert
  · by_contra hlt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hfalse : orBool (fun _ : ι ↦ false) = orBool x :=
      hS (fun _ ↦ false) fun i hi ↦ False.elim (Finset.notMem_empty i (hS0 ▸ hi))
    rw [orBool_false, hx] at hfalse
    exact Bool.noConfusion hfalse

/-- Strict pointwise separation on `Fin 2`: at the all-`true` configuration,
`BooleanFunction.orBool` has pointwise sensitivity $0$ while its pointwise certificate complexity
and block sensitivity both equal $1$. -/
theorem exists_pointwiseSensitivity_lt_pointwiseCertificateComplexity_fin_two :
    ∃ (f : (Fin 2 → Bool) → Bool) (x : Fin 2 → Bool),
      pointwiseSensitivity f x < pointwiseCertificateComplexity f x ∧
      pointwiseCertificateComplexity f x = pointwiseBlockSensitivity f x := by
  let x : Fin 2 → Bool := fun _ ↦ true
  have horx : orBool x = true := orBool_eq_true_of_eq_true (i := 0) rfl
  have hsens0 : pointwiseSensitivity (orBool : (Fin 2 → Bool) → Bool) x = 0 := by
    have hempty : sensitiveCoords (orBool : (Fin 2 → Bool) → Bool) x = ∅ := by
      ext i
      simp only [mem_sensitiveCoords_iff, horx, Finset.notMem_empty, iff_false, not_not]
      fin_cases i
      · exact (orBool_eq_true_of_eq_true (i := 1)
          (by rw [flipCoord_of_ne x (by decide)])).symm
      · exact (orBool_eq_true_of_eq_true (i := 0)
          (by rw [flipCoord_of_ne x (by decide)])).symm
    rw [pointwiseSensitivity_def, hempty, Finset.card_empty]
  have hcert1 : pointwiseCertificateComplexity (orBool : (Fin 2 → Bool) → Bool) x = 1 :=
    pointwiseCertificateComplexity_orBool_of_eq_true horx
  have hbs1 : pointwiseBlockSensitivity (orBool : (Fin 2 → Bool) → Bool) x = 1 := by
    refine le_antisymm ?_ ?_
    · exact hcert1 ▸ pointwiseBlockSensitivity_le_pointwiseCertificateComplexity orBool x
    · have hfam : IsSensitiveBlockFamily (orBool : (Fin 2 → Bool) → Bool) x {{0, 1}} := by
        refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
        · rw [Finset.mem_singleton.mp hB, horx]
          have hflip : flipBlock {0, 1} x = fun _ ↦ false := by
            ext i; fin_cases i <;> simp [x]
          rw [hflip, orBool_false]
          decide
        · rw [Finset.mem_singleton.mp hB₁, Finset.mem_singleton.mp hB₂] at hne
          exact (hne rfl).elim
      simpa using le_pointwiseBlockSensitivity_of_isSensitiveBlockFamily hfam
  exact ⟨orBool, x, by omega, hcert1.trans hbs1.symm⟩

/-- Concrete Boolean derivative and sharpness witnesses on `Fin 2` via `orBool`, `parity`, and
constants:
1. For `orBool` at `fun _ ↦ true`, both first derivatives vanish (`false`) yet the mixed derivative
   is `true` and `{0, 1}ᶜ = ∅` fails to be a certificate (showing the mixed-derivative vanishing
   hypothesis is essential).
2. For `parity` at `fun _ ↦ false`, the mixed derivative vanishes (`false`) yet both first
   derivatives are `true` and `{0, 1}ᶜ = ∅` fails to be a certificate (showing the first-derivative
   hypotheses are essential).
3. For the constant `false` function, all first and mixed derivatives vanish and `{0, 1}ᶜ` is a
   certificate. -/
theorem exists_boolDeriv_witnesses_fin_two :
    (boolDeriv (orBool : (Fin 2 → Bool) → Bool) 0 (fun _ ↦ true) = false ∧
      boolDeriv (orBool : (Fin 2 → Bool) → Bool) 1 (fun _ ↦ true) = false ∧
      boolMixedDeriv (orBool : (Fin 2 → Bool) → Bool) 0 1 (fun _ ↦ true) = true ∧
      ¬ IsCertificate (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ true) ({0, 1}ᶜ)) ∧
    (boolDeriv (parity : (Fin 2 → Bool) → Bool) 0 (fun _ ↦ false) = true ∧
      boolDeriv (parity : (Fin 2 → Bool) → Bool) 1 (fun _ ↦ false) = true ∧
      boolMixedDeriv (parity : (Fin 2 → Bool) → Bool) 0 1 (fun _ ↦ false) = false ∧
      ¬ IsCertificate (parity : (Fin 2 → Bool) → Bool) (fun _ ↦ false) ({0, 1}ᶜ)) ∧
    (boolDeriv (fun _ : Fin 2 → Bool ↦ false) 0 (fun _ ↦ false) = false ∧
      boolMixedDeriv (fun _ : Fin 2 → Bool ↦ false) 0 1 (fun _ ↦ false) = false ∧
      IsCertificate (fun _ : Fin 2 → Bool ↦ false) (fun _ ↦ false) ({0, 1}ᶜ)) := by
  have h10 : orBool (flipCoord 0 (fun _ : Fin 2 ↦ true)) = true :=
    orBool_eq_true_of_eq_true (i := 1) (by rw [flipCoord_of_ne _ (by decide)])
  have h01 : orBool (flipCoord 1 (fun _ : Fin 2 ↦ true)) = true :=
    orBool_eq_true_of_eq_true (i := 0) (by rw [flipCoord_of_ne _ (by decide)])
  have h11 : orBool (fun _ : Fin 2 ↦ true) = true :=
    orBool_eq_true_of_eq_true (i := 0) rfl
  have h00 : flipCoord 0 (flipCoord 1 (fun _ : Fin 2 ↦ true)) = fun _ ↦ false := by
    ext k
    fin_cases k <;> simp [flipCoord_apply]
  have hor_d0 : boolDeriv (orBool : (Fin 2 → Bool) → Bool) 0 (fun _ ↦ true) = false := by
    rw [boolDeriv_eq_false_iff, h11, h10]
  have hor_d1 : boolDeriv (orBool : (Fin 2 → Bool) → Bool) 1 (fun _ ↦ true) = false := by
    rw [boolDeriv_eq_false_iff, h11, h01]
  have hor_d0_at_01 :
      boolDeriv (orBool : (Fin 2 → Bool) → Bool) 0 (flipCoord 1 (fun _ ↦ true)) = true := by
    rw [boolDeriv_eq_true_iff, h01, h00, orBool_false]
    decide
  have hor_mixed :
      boolMixedDeriv (orBool : (Fin 2 → Bool) → Bool) 0 1 (fun _ ↦ true) = true := by
    rw [boolMixedDeriv_def, boolDeriv_eq_true_iff, hor_d0, hor_d0_at_01]
    decide
  have hor_not_cert :
      ¬ IsCertificate (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ true) ({0, 1}ᶜ) := by
    intro hcert
    have heq : orBool (fun _ : Fin 2 ↦ false) = orBool (fun _ : Fin 2 ↦ true) :=
      hcert (fun _ ↦ false) fun i hi ↦ by fin_cases i <;> simp at hi
    rw [orBool_false, h11] at heq
    exact Bool.noConfusion heq
  have hpar_d0 :
      ∀ x : Fin 2 → Bool, boolDeriv (parity : (Fin 2 → Bool) → Bool) 0 x = true := fun x ↦ by
    rw [boolDeriv_eq_true_iff, parity_flipCoord]
    cases parity x <;> decide
  have hpar_d1 : boolDeriv (parity : (Fin 2 → Bool) → Bool) 1 (fun _ ↦ false) = true := by
    rw [boolDeriv_eq_true_iff, parity_flipCoord]
    cases parity (fun _ : Fin 2 ↦ false) <;> decide
  have hpar_mixed :
      boolMixedDeriv (parity : (Fin 2 → Bool) → Bool) 0 1 (fun _ ↦ false) = false := by
    rw [boolMixedDeriv_def, boolDeriv_eq_false_iff, hpar_d0, hpar_d0]
  have hpar_not_cert :
      ¬ IsCertificate (parity : (Fin 2 → Bool) → Bool) (fun _ ↦ false) ({0, 1}ᶜ) := by
    intro hcert
    have heq := hcert (flipCoord 0 (fun _ : Fin 2 ↦ false)) fun i hi ↦ by
      fin_cases i <;> simp at hi
    rw [parity_flipCoord, parity_false] at heq
    exact Bool.noConfusion heq
  refine ⟨⟨hor_d0, hor_d1, hor_mixed, hor_not_cert⟩,
    ⟨hpar_d0 _, hpar_d1, hpar_mixed, hpar_not_cert⟩, ?_, ?_, ?_⟩
  · simp [boolDeriv_def]
  · simp [boolMixedDeriv_def, boolDeriv_def]
  · intro y _; rfl

/-- Explicit sensitive block family of `BooleanFunction.orBool` at the all-`false` configuration
on `Fin 2`: `{{0}, {1}, {0, 1}}`. -/
theorem sensitiveBlocks_orBool_false_fin_two :
    sensitiveBlocks (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) = {{0}, {1}, {0, 1}} := by
  ext B
  rw [mem_sensitiveBlocks_iff, orBool_false]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hne
    have hBne : B ≠ ∅ := by rintro rfl; simp at hne
    by_cases h0 : (0 : Fin 2) ∈ B <;> by_cases h1 : (1 : Fin 2) ∈ B
    · right; right; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · exact absurd (Finset.eq_empty_of_forall_notMem fun i ↦ by fin_cases i <;> simp [h0, h1]) hBne
  · rintro (rfl | rfl | rfl)
    · have ht : orBool (flipBlock {0} (fun _ : Fin 2 ↦ false)) = true :=
        orBool_eq_true_of_eq_true (i := 0) (by simp)
      rw [ht]; decide
    · have ht : orBool (flipBlock {1} (fun _ : Fin 2 ↦ false)) = true :=
        orBool_eq_true_of_eq_true (i := 1) (by simp)
      rw [ht]; decide
    · have ht : orBool (flipBlock {0, 1} (fun _ : Fin 2 ↦ false)) = true :=
        orBool_eq_true_of_eq_true (i := 0) (by simp)
      rw [ht]; decide

/-- Explicit inclusion-minimal sensitive block family of `BooleanFunction.orBool` at the
all-`false` configuration on `Fin 2`: `{{0}, {1}}`. -/
theorem minimalSensitiveBlocks_orBool_false_fin_two :
    minimalSensitiveBlocks (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) = {{0}, {1}} := by
  ext B
  rw [mem_minimalSensitiveBlocks_iff, sensitiveBlocks_orBool_false_fin_two]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hmin⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (hmin {0} (Or.inl rfl) (by decide)) (by decide)
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, fun B' hB' hsub ↦ by
        rcases hB' with rfl | rfl | rfl <;> first | rfl | exact absurd hsub (by decide)⟩
    · exact ⟨Or.inr (Or.inl rfl), fun B' hB' hsub ↦ by
        rcases hB' with rfl | rfl | rfl <;> first | rfl | exact absurd hsub (by decide)⟩

/-- Strict inclusion between minimal and all sensitive blocks on `Fin 2` for `orBool` at
all-`false`: `{0, 1}` is a sensitive block yet not inclusion-minimal. -/
theorem minimalSensitiveBlocks_ssubset_sensitiveBlocks_orBool_false_fin_two :
    minimalSensitiveBlocks (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) ⊂
      sensitiveBlocks (orBool : (Fin 2 → Bool) → Bool) (fun _ ↦ false) := by
  rw [minimalSensitiveBlocks_orBool_false_fin_two, sensitiveBlocks_orBool_false_fin_two]
  decide

end EvaluationsAndWitnesses

end BooleanFunction
