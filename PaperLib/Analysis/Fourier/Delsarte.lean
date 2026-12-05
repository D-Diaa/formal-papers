module

public import PaperLib.Analysis.Fourier.FiniteAbelian

/-!
# Delsarte's Fourier-Analytic Linear Programming Bound on Finite Abelian Groups

Given a finite additive abelian group $G$ and a forbidden subset $A \subseteq G$, a finite subset
$B \subseteq G$ is $A$-difference-avoiding if $b - b' \notin A$ for all distinct $b, b' \in B$.
Delsarte's linear programming method bounds $|B|$ via real-valued primal witnesses
$f \colon G \to \mathbb{R}$ satisfying $f|_{A^c} \le 0$ and
$\mathrm{Re}\,\widehat{f}(\gamma) \ge 0$ for every additive character $\gamma \in \widehat{G}$,
while dual witnesses $h \colon G \to \mathbb{R}$ certify lower bounds on the optimal LP value.

Built directly on `AddChar.dft`, `AddChar.dftInv_dft_apply`, and `AddChar.sum_inner_dft_eq` from
`PaperLib.Analysis.Fourier.FiniteAbelian`.

## Main declarations

* `Set.IsSymmetricZero`, `Finset.IsDifferenceAvoiding`: symmetric subsets containing $0$ and
  difference-avoiding finite subsets, with closure and invariance APIs.
* `AddChar.realDft`, `AddChar.realDftRe`, `AddChar.realDft_eq_dft_neg`: real-valued DFT and its
  real part, bridged to `AddChar.dft`.
* `AddChar.sum_conj_mul_realDft`, `AddChar.sum_realDft`, `AddChar.sum_realDftRe`: Fourier inversion
  identities for real-valued functions.
* `AddChar.norm_sq_sum_addChar`, `AddChar.sum_realDft_mul_norm_sq`,
  `AddChar.sum_realDftRe_mul_norm_sq`, `AddChar.sum_realDftRe_mul_realDftRe`,
  `AddChar.sum_realDftRe_mul_realDftRe_of_even_right`,
  `AddChar.sum_realDftRe_mul_realDftRe_of_even_left`: character-sum and bilinear Plancherel
  identities.
* `AddChar.IsDelsarteWitness`, `AddChar.IsRealDelsarteWitness`, `AddChar.IsDualDelsarteWitness`:
  primal, real-spectrum primal, and dual Delsarte LP witnesses.
* `AddChar.card_mul_realDftRe_zero_le`, `AddChar.IsDelsarteWitness.card_mul_realDftRe_zero_le`,
  `AddChar.card_le_mul_card_div_realDftRe_zero`,
  `AddChar.IsDelsarteWitness.card_le_mul_card_div_realDftRe_zero`: primal Delsarte LP upper bounds.
* `AddChar.realDftRe_zero_mul_le_mul_card`, `AddChar.le_mul_card_div_realDftRe_zero_of_dual`,
  `AddChar.realDftRe_zero_mul_le_mul_card_of_even_primal`,
  `AddChar.IsDualDelsarteWitness.realDftRe_zero_mul_le_mul_card_of_neg_mem`: dual Delsarte LP
  optimality lower bounds.
* `AddChar.zmodFourPrimalWitness`, `AddChar.zmodFourDualWitness`, `AddChar.zmodFour_delsarte_tight`:
  nontrivial positive/negative witnesses and tight saturation on $\mathbb{Z}/4\mathbb{Z}$.
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### Symmetric Zero Sets -/

namespace Set

section SymmetricZero

variable {G : Type*} [AddGroup G]

/-- A subset $A \subseteq G$ of an additive group is a *symmetric zero set* if $0 \in A$ and $A$ is
closed under negation ($x \in A \implies -x \in A$). -/
def IsSymmetricZero (A : Set G) : Prop :=
  0 ∈ A ∧ ∀ x ∈ A, -x ∈ A

theorem isSymmetricZero_def (A : Set G) :
    A.IsSymmetricZero = (0 ∈ A ∧ ∀ x ∈ A, -x ∈ A) := by rfl

@[simp, grind =] theorem isSymmetricZero_iff (A : Set G) :
    A.IsSymmetricZero ↔ 0 ∈ A ∧ ∀ x ∈ A, -x ∈ A := by rfl

theorem IsSymmetricZero.zero_mem {A : Set G} (hA : A.IsSymmetricZero) : 0 ∈ A := hA.1

theorem IsSymmetricZero.neg_mem {A : Set G} (hA : A.IsSymmetricZero) {x : G} (hx : x ∈ A) :
    -x ∈ A := hA.2 x hx

theorem IsSymmetricZero.neg_mem_iff {A : Set G} (hA : A.IsSymmetricZero) {x : G} :
    -x ∈ A ↔ x ∈ A := ⟨fun h ↦ by simpa using hA.neg_mem h, fun h ↦ hA.neg_mem h⟩

theorem IsSymmetricZero.sub_mem_comm {A : Set G} (hA : A.IsSymmetricZero) {x y : G} :
    x - y ∈ A ↔ y - x ∈ A := by rw [← hA.neg_mem_iff, neg_sub]

theorem isSymmetricZero_singleton_zero : ({0} : Set G).IsSymmetricZero :=
  ⟨rfl, fun _ hx ↦ by simp [Set.mem_singleton_iff.mp hx]⟩

theorem isSymmetricZero_univ : (Set.univ : Set G).IsSymmetricZero :=
  ⟨trivial, fun _ _ ↦ trivial⟩

theorem IsSymmetricZero.inter {A B : Set G} (hA : A.IsSymmetricZero) (hB : B.IsSymmetricZero) :
    (A ∩ B).IsSymmetricZero :=
  ⟨⟨hA.zero_mem, hB.zero_mem⟩, fun _ hx ↦ ⟨hA.neg_mem hx.1, hB.neg_mem hx.2⟩⟩

theorem IsSymmetricZero.union {A B : Set G} (hA : A.IsSymmetricZero) (hB : B.IsSymmetricZero) :
    (A ∪ B).IsSymmetricZero :=
  ⟨Or.inl hA.zero_mem, fun _ hx ↦
    hx.elim (fun h ↦ Or.inl (hA.neg_mem h)) (fun h ↦ Or.inr (hB.neg_mem h))⟩

theorem isSymmetricZero_preimage_addEquiv {H : Type*} [AddGroup H] (e : G ≃+ H) (A : Set H) :
    (e ⁻¹' A).IsSymmetricZero ↔ A.IsSymmetricZero := by
  refine ⟨fun h ↦ ⟨by simpa using h.zero_mem, fun y hy ↦ ?_⟩,
    fun h ↦ ⟨by simpa using h.zero_mem, fun x hx ↦ ?_⟩⟩
  · simpa [map_neg] using h.neg_mem (show e.symm y ∈ e ⁻¹' A by simp [hy])
  · simpa [map_neg] using h.neg_mem hx

/-- Positive nontrivial witness: $\{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$ is a symmetric zero
set with nonempty proper complement and nonzero element $2$. -/
theorem isSymmetricZero_zmodFourPair : ({0, 2} : Set (ZMod 4)).IsSymmetricZero := by
  refine ⟨by simp, fun x hx ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hx2
  · simp
  · rw [Set.mem_singleton_iff.mp hx2]; decide

/-- Negative nontrivial witness: $\{0, 1\} \subseteq \mathbb{Z}/4\mathbb{Z}$ is not a symmetric
zero set because $-1 = 3 \notin \{0, 1\}$. -/
theorem not_isSymmetricZero_zmodFourZeroOne : ¬ ({0, 1} : Set (ZMod 4)).IsSymmetricZero := by
  intro h
  have hneg := h.neg_mem (show (1 : ZMod 4) ∈ ({0, 1} : Set (ZMod 4)) by simp)
  exact absurd hneg (by decide)

end SymmetricZero

end Set

/-! ### Difference-Avoiding Finite Subsets -/

namespace Finset

section Sub

variable {G : Type*} [Sub G]

/-- A finite subset $B \subseteq G$ is *$A$-difference-avoiding* if $b - b' \notin A$ for all
distinct elements $b, b' \in B$. -/
def IsDifferenceAvoiding (A : Set G) (B : Finset G) : Prop :=
  ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → b - b' ∉ A

theorem isDifferenceAvoiding_def (A : Set G) (B : Finset G) :
    IsDifferenceAvoiding A B = (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → b - b' ∉ A) := by rfl

@[simp, grind =] theorem isDifferenceAvoiding_iff (A : Set G) (B : Finset G) :
    IsDifferenceAvoiding A B ↔ ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → b - b' ∉ A := by rfl

theorem isDifferenceAvoiding_empty (A : Set G) :
    IsDifferenceAvoiding A (∅ : Finset G) := by simp

theorem isDifferenceAvoiding_singleton (A : Set G) (x : G) :
    IsDifferenceAvoiding A ({x} : Finset G) := by simp

theorem IsDifferenceAvoiding.subset {A : Set G} {B B' : Finset G}
    (hB : IsDifferenceAvoiding A B) (hsub : B' ⊆ B) : IsDifferenceAvoiding A B' :=
  fun b hb b' hb' hne ↦ hB b (hsub hb) b' (hsub hb') hne

theorem IsDifferenceAvoiding.mono_left {A A' : Set G} {B : Finset G}
    (hB : IsDifferenceAvoiding A B) (hsub : A' ⊆ A) : IsDifferenceAvoiding A' B :=
  fun b hb b' hb' hne hmem ↦ hB b hb b' hb' hne (hsub hmem)

end Sub

section Invariance

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- Right translation preserves difference-avoidance in any additive group. -/
theorem isDifferenceAvoiding_map_addRight (A : Set G) (B : Finset G) (t : G) :
    IsDifferenceAvoiding A (B.map (Equiv.addRight t).toEmbedding) ↔
      IsDifferenceAvoiding A B := by
  constructor
  · intro h b hb b' hb' hne
    let e := (Equiv.addRight t).toEmbedding
    have h1 : b + t ∈ B.map e := Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have h2 : b' + t ∈ B.map e := Finset.mem_map.mpr ⟨b', hb', rfl⟩
    simpa [add_sub_add_right_eq_sub] using
      h (b + t) h1 (b' + t) h2 (fun heq ↦ hne (add_right_cancel heq))
  · intro h x hx y hy hne
    rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    simpa [add_sub_add_right_eq_sub] using h b hb b' hb' (fun heq ↦ hne (by simp [heq]))

/-- Transporting a difference-avoiding set along an additive group isomorphism corresponds to taking
the preimage of the forbidden set. -/
theorem isDifferenceAvoiding_map_addEquiv (e : G ≃+ H) (A : Set H) (B : Finset G) :
    IsDifferenceAvoiding A (B.map e.toEmbedding) ↔ IsDifferenceAvoiding (e ⁻¹' A) B := by
  constructor
  · intro h b hb b' hb' hne hmem
    have hsub : e b - e b' ∈ A := by rw [← map_sub]; exact hmem
    have hb1 : e b ∈ B.map e.toEmbedding := Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have hb2 : e b' ∈ B.map e.toEmbedding := Finset.mem_map.mpr ⟨b', hb', rfl⟩
    exact h (e b) hb1 (e b') hb2 (fun heq ↦ hne (e.injective heq)) hsub
  · intro h x hx y hy hne hmem
    rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    have hpre : b - b' ∈ e ⁻¹' A := by change e (b - b') ∈ A; rw [map_sub]; exact hmem
    exact h b hb b' hb' (fun heq ↦ hne (by simp [heq])) hpre

/-- Transporting both the forbidden set and the subset along an additive group isomorphism preserves
difference-avoidance. -/
theorem isDifferenceAvoiding_image_addEquiv (e : G ≃+ H) (A : Set G) (B : Finset G) :
    IsDifferenceAvoiding (e '' A) (B.map e.toEmbedding) ↔ IsDifferenceAvoiding A B := by
  rw [isDifferenceAvoiding_map_addEquiv, Set.preimage_image_eq A e.injective]

end Invariance

section AddCommGroupInvariance

variable {G : Type*} [AddCommGroup G]

/-- Left translation preserves difference-avoidance in any additive abelian group. -/
theorem isDifferenceAvoiding_map_addLeft (A : Set G) (B : Finset G) (t : G) :
    IsDifferenceAvoiding A (B.map (Equiv.addLeft t).toEmbedding) ↔
      IsDifferenceAvoiding A B := by
  have heq : B.map (Equiv.addLeft t).toEmbedding = B.map (Equiv.addRight t).toEmbedding := by
    ext x; simp [add_comm]
  rw [heq, isDifferenceAvoiding_map_addRight]

/-- Negation preserves difference-avoidance when the forbidden set is closed under negation. -/
theorem isDifferenceAvoiding_map_neg_of_neg_mem {A : Set G} (hA : ∀ x ∈ A, -x ∈ A)
    (B : Finset G) :
    IsDifferenceAvoiding A (B.map (Equiv.neg G).toEmbedding) ↔ IsDifferenceAvoiding A B := by
  have hpre : (AddEquiv.neg G) ⁻¹' A = A := by
    ext x; exact ⟨fun hx ↦ by simpa using hA (-x) hx, fun hx ↦ hA x hx⟩
  exact (isDifferenceAvoiding_map_addEquiv (AddEquiv.neg G) A B).trans (by rw [hpre])

/-- Negation preserves difference-avoidance for any symmetric zero set. -/
theorem isDifferenceAvoiding_map_neg_of_isSymmetricZero {A : Set G} (hA : A.IsSymmetricZero)
    (B : Finset G) :
    IsDifferenceAvoiding A (B.map (Equiv.neg G).toEmbedding) ↔ IsDifferenceAvoiding A B :=
  isDifferenceAvoiding_map_neg_of_neg_mem (fun _ hx ↦ hA.neg_mem hx) B

/-- Positive nontrivial witness: $\{0, 1\} \subseteq \mathbb{Z}/4\mathbb{Z}$ avoids differences in
$\{0, 2\}$. -/
theorem isDifferenceAvoiding_zmodFourPair_zeroOne :
    IsDifferenceAvoiding ({0, 2} : Set (ZMod 4)) ({0, 1} : Finset (ZMod 4)) := by
  intro b hb b' hb' hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb hb'
  rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

/-- Negative nontrivial witness: $\{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$ does not avoid
differences in $\{0, 2\}$. -/
theorem not_isDifferenceAvoiding_zmodFourPair_zeroTwo :
    ¬ IsDifferenceAvoiding ({0, 2} : Set (ZMod 4)) ({0, 2} : Finset (ZMod 4)) :=
  fun h ↦ h 2 (by simp) 0 (by simp) (by decide) (by simp)

end AddCommGroupInvariance

end Finset

/-! ### Real-Valued Discrete Fourier Transform Bridge on `AddChar.dft` -/

namespace AddChar

section RealDft

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The real-valued discrete Fourier transform
$\widehat{f}(\gamma) = \sum_{x \in G} \gamma(x)\,f(x) \in \mathbb{C}$ of a function
$f \colon G \to \mathbb{R}$ on a finite additive abelian group $G$, following the positive-character
convention of Delsarte's LP bound. -/
noncomputable def realDft (f : G → ℝ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x : G, γ x * (f x : ℂ)

theorem realDft_def (f : G → ℝ) :
    realDft f = fun γ : AddChar G ℂ ↦ ∑ x : G, γ x * (f x : ℂ) := by rfl

@[simp, grind =] theorem realDft_apply (f : G → ℝ) (γ : AddChar G ℂ) :
    realDft f γ = ∑ x : G, γ x * (f x : ℂ) := by rfl

/-- The real part $\mathrm{Re}\,\widehat{f}(\gamma)$ of the discrete Fourier transform
`AddChar.realDft f γ`. -/
noncomputable def realDftRe (f : G → ℝ) (γ : AddChar G ℂ) : ℝ :=
  (realDft f γ).re

theorem realDftRe_def (f : G → ℝ) :
    realDftRe f = fun γ : AddChar G ℂ ↦ (realDft f γ).re := by rfl

@[simp, grind =] theorem realDftRe_apply (f : G → ℝ) (γ : AddChar G ℂ) :
    realDftRe f γ = (realDft f γ).re := by rfl

/-- Explicit real-sum formula for `AddChar.realDftRe`. -/
theorem realDftRe_eq_sum_re_mul (f : G → ℝ) (γ : AddChar G ℂ) :
    realDftRe f γ = ∑ x : G, (γ x).re * f x := by
  rw [realDftRe_apply, realDft_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Bridge between `AddChar.realDft` and `AddChar.dft`: `realDft f γ = dft (f · : ℂ) (-γ)`. -/
theorem realDft_eq_dft_neg (f : G → ℝ) (γ : AddChar G ℂ) :
    realDft f γ = dft (fun x ↦ (f x : ℂ)) (-γ) := by
  rw [realDft_apply, dft_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_apply, neg_neg, smul_eq_mul]

/-- Companion bridge expressing `AddChar.dft` of a real-valued function via `AddChar.realDft`. -/
theorem dft_ofReal_eq_realDft_neg (f : G → ℝ) (γ : AddChar G ℂ) :
    dft (fun x ↦ (f x : ℂ)) γ = realDft f (-γ) := by
  rw [realDft_eq_dft_neg, neg_neg]

@[simp] theorem realDft_zero : realDft (0 : G → ℝ) = 0 := by ext γ; simp

@[simp] theorem realDftRe_zero : realDftRe (0 : G → ℝ) = 0 := by ext γ; simp

theorem realDft_add (f g : G → ℝ) : realDft (f + g) = realDft f + realDft g := by
  ext γ; simp [Finset.sum_add_distrib, mul_add]

theorem realDft_smul (c : ℝ) (f : G → ℝ) : realDft (c • f) = (c : ℂ) • realDft f := by
  ext γ
  simp only [realDft_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem realDft_neg (f : G → ℝ) : realDft (-f) = -realDft f := by
  ext γ; simp [Finset.sum_neg_distrib]

theorem realDft_sub (f g : G → ℝ) : realDft (f - g) = realDft f - realDft g := by
  rw [sub_eq_add_neg, realDft_add, realDft_neg, ← sub_eq_add_neg]

theorem realDftRe_add (f g : G → ℝ) : realDftRe (f + g) = realDftRe f + realDftRe g := by
  ext γ; rw [Pi.add_apply, realDftRe_apply, realDft_add, Pi.add_apply, Complex.add_re]; rfl

theorem realDftRe_smul (c : ℝ) (f : G → ℝ) : realDftRe (c • f) = c • realDftRe f := by
  ext γ
  rw [Pi.smul_apply, realDftRe_apply, realDft_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

@[simp] theorem realDftRe_neg (f : G → ℝ) : realDftRe (-f) = -realDftRe f := by
  ext γ; rw [Pi.neg_apply, realDftRe_apply, realDft_neg, Pi.neg_apply, Complex.neg_re]; rfl

theorem realDftRe_sub (f g : G → ℝ) : realDftRe (f - g) = realDftRe f - realDftRe g := by
  rw [sub_eq_add_neg, realDftRe_add, realDftRe_neg, ← sub_eq_add_neg]

/-- Evaluation of `AddChar.realDft f` at the trivial character sums $f$ over $G$. -/
theorem realDft_apply_zero_char (f : G → ℝ) :
    realDft f 0 = ∑ x : G, (f x : ℂ) := by simp

/-- Evaluation of `AddChar.realDftRe f` at the trivial character sums $f$ over $G$. -/
theorem realDftRe_apply_zero_char (f : G → ℝ) :
    realDftRe f 0 = ∑ x : G, f x := by
  rw [realDftRe_apply, realDft_apply_zero_char, Complex.re_sum]; simp

/-- Negating the character conjugates `AddChar.realDft f`. -/
theorem realDft_neg_char (f : G → ℝ) (γ : AddChar G ℂ) :
    realDft f (-γ) = conj (realDft f γ) := by
  rw [realDft_apply, realDft_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, Complex.conj_ofReal, neg_apply, map_neg_eq_inv, inv_apply_eq_conj]

/-- `AddChar.realDftRe f` is invariant under character negation. -/
theorem realDftRe_neg_char (f : G → ℝ) (γ : AddChar G ℂ) :
    realDftRe f (-γ) = realDftRe f γ := by
  rw [realDftRe_apply, realDft_neg_char, Complex.conj_re, realDftRe_apply]

/-- Composing a real-valued function with negation conjugates its Fourier transform. -/
theorem realDft_comp_neg (f : G → ℝ) (γ : AddChar G ℂ) :
    realDft (fun x ↦ f (-x)) γ = conj (realDft f γ) := by
  rw [← realDft_neg_char, realDft_apply, realDft_apply]
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ ↦ by rw [Equiv.neg_apply, neg_apply, neg_neg]

/-- An even real-valued function $f(-x) = f(x)$ has purely real Fourier transform. -/
theorem im_realDft_eq_zero_of_even {f : G → ℝ} (heven : ∀ x : G, f (-x) = f x)
    (γ : AddChar G ℂ) : (realDft f γ).im = 0 := by
  have hconj : conj (realDft f γ) = realDft f γ := by rw [← realDft_comp_neg]; simp [heven]
  have him : -(realDft f γ).im = (realDft f γ).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- For an even real-valued function, `AddChar.realDft f γ` equals `(realDftRe f γ : ℂ)`. -/
theorem realDft_eq_ofReal_realDftRe_of_even {f : G → ℝ} (heven : ∀ x : G, f (-x) = f x)
    (γ : AddChar G ℂ) : realDft f γ = (realDftRe f γ : ℂ) :=
  Complex.ext (by simp) (by simpa using im_realDft_eq_zero_of_even heven γ)

/-! ### Fourier Inversion and Plancherel Identities for Real-Valued Functions -/

/-- Exact Fourier inversion for `AddChar.realDft`:
$\sum_{\gamma \in \widehat{G}} \overline{\gamma(x)}\,\widehat{f}(\gamma) = |G|\,f(x)$. -/
theorem sum_conj_mul_realDft (f : G → ℝ) (x : G) :
    ∑ γ : AddChar G ℂ, conj (γ x) * realDft f γ = (Fintype.card G : ℂ) * (f x : ℂ) := by
  have hinv := dftInv_dft_apply (fun y : G ↦ (f y : ℂ)) x
  rw [dftInv_apply, smul_eq_mul] at hinv
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ χ : AddChar G ℂ, χ x * dft (fun y : G ↦ (f y : ℂ)) χ =
      (Fintype.card G : ℂ) * (f x : ℂ) := by
    simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard] using
      congrArg ((Fintype.card G : ℂ) * ·) hinv
  rw [← hsum]
  refine Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun γ ↦ ?_
  rw [Equiv.neg_apply, realDft_eq_dft_neg, neg_apply, map_neg_eq_inv, inv_apply_eq_conj]

/-- Fourier inversion at the origin:
$\sum_{\gamma \in \widehat{G}} \widehat{f}(\gamma) = |G|\,f(0)$. -/
theorem sum_realDft (f : G → ℝ) :
    ∑ γ : AddChar G ℂ, realDft f γ = (Fintype.card G : ℂ) * (f 0 : ℂ) := by
  simpa using sum_conj_mul_realDft f 0

/-- Real Fourier inversion at the origin:
$\sum_{\gamma \in \widehat{G}} \mathrm{Re}\,\widehat{f}(\gamma) = |G|\,f(0)$. -/
theorem sum_realDftRe (f : G → ℝ) :
    ∑ γ : AddChar G ℂ, realDftRe f γ = (Fintype.card G : ℝ) * f 0 := by
  simpa [realDftRe_apply, Complex.re_sum, Complex.mul_re] using congrArg Complex.re (sum_realDft f)

omit [Fintype G] in
/-- Complex expansion of the squared modulus of a finite character sum:
$\bigl|\sum_{b \in B} \gamma(b)\bigr|^2 = \sum_{b, b' \in B} \gamma(b - b')$. -/
theorem ofReal_norm_sq_sum_addChar [Finite G] (B : Finset G) (γ : AddChar G ℂ) :
    ((‖∑ b ∈ B, γ b‖ ^ 2 : ℝ) : ℂ) = ∑ b ∈ B, ∑ b' ∈ B, γ (b - b') := by
  have hnorm : ((‖∑ b ∈ B, γ b‖ ^ 2 : ℝ) : ℂ) =
      (∑ b ∈ B, γ b) * conj (∑ b' ∈ B, γ b') := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv, inv_apply_eq_conj]

omit [Fintype G] in
/-- Real expansion of the squared modulus of a finite character sum:
$\bigl|\sum_{b \in B} \gamma(b)\bigr|^2 = \sum_{b, b' \in B} \mathrm{Re}\,\gamma(b - b')$. -/
theorem norm_sq_sum_addChar [Finite G] (B : Finset G) (γ : AddChar G ℂ) :
    ‖∑ b ∈ B, γ b‖ ^ 2 = ∑ b ∈ B, ∑ b' ∈ B, (γ (b - b')).re := by
  have h := congrArg Complex.re (ofReal_norm_sq_sum_addChar B γ)
  rw [Complex.ofReal_re] at h
  simpa [Complex.re_sum] using h

/-- Complex Plancherel identity pairing `AddChar.realDft f` against the squared character sum of a
finite subset $B \subseteq G$:
$\sum_{\gamma \in \widehat{G}} \widehat{f}(\gamma)\,\bigl|\sum_{b \in B} \gamma(b)\bigr|^2 =
|G| \sum_{b, b' \in B} f(b - b')$. -/
theorem sum_realDft_mul_norm_sq (f : G → ℝ) (B : Finset G) :
    ∑ γ : AddChar G ℂ, realDft f γ * ((‖∑ b ∈ B, γ b‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card G : ℂ) * ∑ b ∈ B, ∑ b' ∈ B, (f (b - b') : ℂ) := by
  have hconj (γ : AddChar G ℂ) :
      ((‖∑ b ∈ B, γ b‖ ^ 2 : ℝ) : ℂ) =
        ∑ b ∈ B, ∑ b' ∈ B, conj (γ (b - b')) := by
    rw [ofReal_norm_sq_sum_addChar, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← inv_apply_eq_conj, ← map_neg_eq_inv, neg_sub]
  simp_rw [hconj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _), sum_conj_mul_realDft]

/-- Real Plancherel identity pairing `AddChar.realDftRe f` against the squared character sum of a
finite subset $B \subseteq G$. -/
theorem sum_realDftRe_mul_norm_sq (f : G → ℝ) (B : Finset G) :
    ∑ γ : AddChar G ℂ, realDftRe f γ * ‖∑ b ∈ B, γ b‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ b ∈ B, ∑ b' ∈ B, f (b - b') := by
  have h := congrArg Complex.re (sum_realDft_mul_norm_sq f B)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero] at h
  exact h

/-- Sesquilinear Plancherel identity for `AddChar.realDft`. -/
theorem sum_conj_realDft_mul_realDft (f g : G → ℝ) :
    ∑ γ : AddChar G ℂ, conj (realDft f γ) * realDft g γ =
      (Fintype.card G : ℂ) * ∑ x : G, (f x : ℂ) * (g x : ℂ) := by
  have hinner := sum_inner_dft_eq (fun x : G ↦ (f x : ℂ)) (fun x : G ↦ (g x : ℂ))
  have hlhs :
      ∑ γ : AddChar G ℂ, conj (realDft f γ) * realDft g γ =
        ∑ χ : AddChar G ℂ, ⟪dft (fun x : G ↦ (f x : ℂ)) χ,
          dft (fun x : G ↦ (g x : ℂ)) χ⟫_ℂ :=
    Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun _ ↦ by
      rw [Equiv.neg_apply, realDft_eq_dft_neg, realDft_eq_dft_neg, RCLike.inner_apply, mul_comm]
  rw [hlhs, hinner]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm])

/-- Untwisted bilinear Plancherel identity for `AddChar.realDft`. -/
theorem sum_realDft_mul_realDft (f g : G → ℝ) :
    ∑ γ : AddChar G ℂ, realDft f γ * realDft g γ =
      (Fintype.card G : ℂ) * ∑ x : G, (f (-x) : ℂ) * (g x : ℂ) := by
  have h := sum_conj_realDft_mul_realDft (fun x ↦ f (-x)) g
  have hlhs :
      ∑ γ : AddChar G ℂ, conj (realDft (fun x ↦ f (-x)) γ) * realDft g γ =
        ∑ γ : AddChar G ℂ, realDft f γ * realDft g γ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [realDft_comp_neg, Complex.conj_conj]
  rwa [hlhs] at h

/-- General bilinear Plancherel identity for `AddChar.realDftRe`:
$\sum_{\gamma \in \widehat{G}} \mathrm{Re}\,\widehat{f}(\gamma)\,\mathrm{Re}\,\widehat{g}(\gamma) =
\frac{|G|}{2} \sum_{x \in G} (f(x) + f(-x))\,g(x)$. -/
theorem sum_realDftRe_mul_realDftRe (f g : G → ℝ) :
    ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe g γ =
      (Fintype.card G : ℝ) / 2 * ∑ x : G, (f x + f (-x)) * g x := by
  have h1 := congrArg Complex.re (sum_conj_realDft_mul_realDft f g)
  have h2 := congrArg Complex.re (sum_realDft_mul_realDft f g)
  simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, neg_mul, sub_neg_eq_add, mul_zero,
    zero_mul, sub_zero] at h1 h2
  have hsum_lhs :
      (∑ γ : AddChar G ℂ, ((realDft f γ).re * (realDft g γ).re +
          (realDft f γ).im * (realDft g γ).im)) +
        (∑ γ : AddChar G ℂ, ((realDft f γ).re * (realDft g γ).re -
          (realDft f γ).im * (realDft g γ).im)) =
        2 * ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe g γ := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [realDftRe_apply]; ring
  have hsum_rhs :
      (Fintype.card G : ℝ) * ∑ x : G, f x * g x +
        (Fintype.card G : ℝ) * ∑ x : G, f (-x) * g x =
        (Fintype.card G : ℝ) * ∑ x : G, (f x + f (-x)) * g x := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  linarith

/-- Bilinear Plancherel identity for `AddChar.realDftRe` when the right factor is even. -/
theorem sum_realDftRe_mul_realDftRe_of_even_right (f g : G → ℝ) (hg : ∀ x : G, g (-x) = g x) :
    ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe g γ =
      (Fintype.card G : ℝ) * ∑ x : G, f x * g x := by
  rw [sum_realDftRe_mul_realDftRe]
  have hneg : ∑ x : G, f (-x) * g x = ∑ x : G, f x * g x :=
    Fintype.sum_equiv (Equiv.neg G) _ _ fun x ↦ by rw [Equiv.neg_apply, hg x]
  have hsum : ∑ x : G, (f x + f (-x)) * g x = 2 * ∑ x : G, f x * g x := by
    calc ∑ x : G, (f x + f (-x)) * g x
        = ∑ x : G, (f x * g x + f (-x) * g x) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ x : G, f x * g x + ∑ x : G, f (-x) * g x := Finset.sum_add_distrib
      _ = 2 * ∑ x : G, f x * g x := by rw [hneg]; ring
  rw [hsum]; ring

/-- Bilinear Plancherel identity for `AddChar.realDftRe` when the left factor is even. -/
theorem sum_realDftRe_mul_realDftRe_of_even_left (f g : G → ℝ) (hf : ∀ x : G, f (-x) = f x) :
    ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe g γ =
      (Fintype.card G : ℝ) * ∑ x : G, f x * g x := by
  simpa [mul_comm] using sum_realDftRe_mul_realDftRe_of_even_right g f hf

end RealDft

/-! ### Primal and Dual Delsarte LP Witnesses and Bounds -/

section DelsarteLP

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A real-valued function $f \colon G \to \mathbb{R}$ is a *primal Delsarte LP witness* for
$A \subseteq G$ if $f(x) \le 0$ for all $x \notin A$ and $\mathrm{Re}\,\widehat{f}(\gamma) \ge 0$
for every character $\gamma \in \widehat{G}$. -/
def IsDelsarteWitness (A : Set G) (f : G → ℝ) : Prop :=
  (∀ x, x ∉ A → f x ≤ 0) ∧ ∀ γ : AddChar G ℂ, 0 ≤ realDftRe f γ

theorem isDelsarteWitness_def (A : Set G) (f : G → ℝ) :
    IsDelsarteWitness A f =
      ((∀ x, x ∉ A → f x ≤ 0) ∧ ∀ γ : AddChar G ℂ, 0 ≤ realDftRe f γ) := by rfl

@[simp, grind =] theorem isDelsarteWitness_iff (A : Set G) (f : G → ℝ) :
    IsDelsarteWitness A f ↔
      (∀ x, x ∉ A → f x ≤ 0) ∧ ∀ γ : AddChar G ℂ, 0 ≤ realDftRe f γ := by rfl

theorem IsDelsarteWitness.nonpos_of_notMem {A : Set G} {f : G → ℝ}
    (hf : IsDelsarteWitness A f) {x : G} (hx : x ∉ A) : f x ≤ 0 := hf.1 x hx

theorem IsDelsarteWitness.realDftRe_nonneg {A : Set G} {f : G → ℝ}
    (hf : IsDelsarteWitness A f) (γ : AddChar G ℂ) : 0 ≤ realDftRe f γ := hf.2 γ

/-- Every primal Delsarte witness satisfies $f(0) \ge 0$ by Fourier inversion at the origin. -/
theorem IsDelsarteWitness.zero_nonneg {A : Set G} {f : G → ℝ}
    (hf : IsDelsarteWitness A f) : 0 ≤ f 0 := by
  have hsum : 0 ≤ (Fintype.card G : ℝ) * f 0 := by
    rw [← sum_realDftRe]; exact Finset.sum_nonneg fun γ _ ↦ hf.realDftRe_nonneg γ
  exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr Fintype.card_pos)

theorem IsDelsarteWitness.mono {A A' : Set G} {f : G → ℝ}
    (hf : IsDelsarteWitness A f) (hsub : A ⊆ A') : IsDelsarteWitness A' f :=
  ⟨fun _ hx ↦ hf.nonpos_of_notMem (fun hmem ↦ hx (hsub hmem)), hf.realDftRe_nonneg⟩

theorem IsDelsarteWitness.add {A : Set G} {f g : G → ℝ}
    (hf : IsDelsarteWitness A f) (hg : IsDelsarteWitness A g) :
    IsDelsarteWitness A (f + g) :=
  ⟨fun _ hx ↦ add_nonpos (hf.nonpos_of_notMem hx) (hg.nonpos_of_notMem hx), fun γ ↦ by
    rw [realDftRe_add, Pi.add_apply]
    exact add_nonneg (hf.realDftRe_nonneg γ) (hg.realDftRe_nonneg γ)⟩

theorem IsDelsarteWitness.smul {A : Set G} {f : G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsDelsarteWitness A f) : IsDelsarteWitness A (c • f) :=
  ⟨fun _ hx ↦ mul_nonpos_of_nonneg_of_nonpos hc (hf.nonpos_of_notMem hx), fun γ ↦ by
    rw [realDftRe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hf.realDftRe_nonneg γ)⟩

/-- A real-valued function $f \colon G \to \mathbb{R}$ is a *real-spectrum Delsarte LP witness* for
$A \subseteq G$ if $f(x) \le 0$ for all $x \notin A$ and every Fourier coefficient
$\widehat{f}(\gamma)$ is real and nonnegative ($\mathrm{Im}\,\widehat{f}(\gamma) = 0$ and
$\mathrm{Re}\,\widehat{f}(\gamma) \ge 0$). -/
def IsRealDelsarteWitness (A : Set G) (f : G → ℝ) : Prop :=
  (∀ x, x ∉ A → f x ≤ 0) ∧
    ∀ γ : AddChar G ℂ, (realDft f γ).im = 0 ∧ 0 ≤ (realDft f γ).re

theorem isRealDelsarteWitness_def (A : Set G) (f : G → ℝ) :
    IsRealDelsarteWitness A f =
      ((∀ x, x ∉ A → f x ≤ 0) ∧
        ∀ γ : AddChar G ℂ, (realDft f γ).im = 0 ∧ 0 ≤ (realDft f γ).re) := by rfl

@[simp, grind =] theorem isRealDelsarteWitness_iff (A : Set G) (f : G → ℝ) :
    IsRealDelsarteWitness A f ↔
      (∀ x, x ∉ A → f x ≤ 0) ∧
        ∀ γ : AddChar G ℂ, (realDft f γ).im = 0 ∧ 0 ≤ (realDft f γ).re := by rfl

theorem IsRealDelsarteWitness.nonpos_of_notMem {A : Set G} {f : G → ℝ}
    (hf : IsRealDelsarteWitness A f) {x : G} (hx : x ∉ A) : f x ≤ 0 := hf.1 x hx

theorem IsRealDelsarteWitness.im_realDft_eq_zero {A : Set G} {f : G → ℝ}
    (hf : IsRealDelsarteWitness A f) (γ : AddChar G ℂ) : (realDft f γ).im = 0 := (hf.2 γ).1

theorem IsRealDelsarteWitness.re_realDft_nonneg {A : Set G} {f : G → ℝ}
    (hf : IsRealDelsarteWitness A f) (γ : AddChar G ℂ) : 0 ≤ (realDft f γ).re := (hf.2 γ).2

theorem IsRealDelsarteWitness.isDelsarteWitness {A : Set G} {f : G → ℝ}
    (hf : IsRealDelsarteWitness A f) : IsDelsarteWitness A f :=
  ⟨fun _ hx ↦ hf.nonpos_of_notMem hx, fun γ ↦ hf.re_realDft_nonneg γ⟩

/-- For an even function $f(-x) = f(x)$, `IsRealDelsarteWitness` and `IsDelsarteWitness` are
equivalent. -/
theorem isRealDelsarteWitness_iff_isDelsarteWitness_of_even {A : Set G} {f : G → ℝ}
    (heven : ∀ x : G, f (-x) = f x) :
    IsRealDelsarteWitness A f ↔ IsDelsarteWitness A f :=
  ⟨IsRealDelsarteWitness.isDelsarteWitness,
    fun hf ↦ ⟨fun _ hx ↦ hf.nonpos_of_notMem hx, fun γ ↦
      ⟨im_realDft_eq_zero_of_even heven γ, hf.realDftRe_nonneg γ⟩⟩⟩

theorem IsDelsarteWitness.isRealDelsarteWitness_of_even {A : Set G} {f : G → ℝ}
    (hf : IsDelsarteWitness A f) (heven : ∀ x : G, f (-x) = f x) :
    IsRealDelsarteWitness A f :=
  (isRealDelsarteWitness_iff_isDelsarteWitness_of_even heven).mpr hf

/-- A real-valued function $h \colon G \to \mathbb{R}$ is a *dual Delsarte LP witness* for a
forbidden set $A \subseteq G$ if $h(0) = 1$, $h(x) \ge 0$ for all $x \notin A$, $h(x) = 0$ for all
$x \in A \setminus \{0\}$, and $\mathrm{Re}\,\widehat{h}(\gamma) \ge 0$ for every character
$\gamma \in \widehat{G}$. -/
def IsDualDelsarteWitness (A : Set G) (h : G → ℝ) : Prop :=
  h 0 = 1 ∧ (∀ x, x ∉ A → 0 ≤ h x) ∧ (∀ x ∈ A, x ≠ 0 → h x = 0) ∧
    ∀ γ : AddChar G ℂ, 0 ≤ realDftRe h γ

theorem isDualDelsarteWitness_def (A : Set G) (h : G → ℝ) :
    IsDualDelsarteWitness A h =
      (h 0 = 1 ∧ (∀ x, x ∉ A → 0 ≤ h x) ∧ (∀ x ∈ A, x ≠ 0 → h x = 0) ∧
        ∀ γ : AddChar G ℂ, 0 ≤ realDftRe h γ) := by rfl

@[simp, grind =] theorem isDualDelsarteWitness_iff (A : Set G) (h : G → ℝ) :
    IsDualDelsarteWitness A h ↔
      h 0 = 1 ∧ (∀ x, x ∉ A → 0 ≤ h x) ∧ (∀ x ∈ A, x ≠ 0 → h x = 0) ∧
        ∀ γ : AddChar G ℂ, 0 ≤ realDftRe h γ := by rfl

theorem IsDualDelsarteWitness.apply_zero {A : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) : h 0 = 1 := hh.1

theorem IsDualDelsarteWitness.nonneg_of_notMem {A : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) {x : G} (hx : x ∉ A) : 0 ≤ h x := hh.2.1 x hx

theorem IsDualDelsarteWitness.eq_zero_of_mem_of_ne_zero {A : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) {x : G} (hx : x ∈ A) (hne : x ≠ 0) : h x = 0 :=
  hh.2.2.1 x hx hne

theorem IsDualDelsarteWitness.realDftRe_nonneg {A : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) (γ : AddChar G ℂ) : 0 ≤ realDftRe h γ := hh.2.2.2 γ

/-- Every dual Delsarte witness is everywhere nonnegative on $G$. -/
theorem IsDualDelsarteWitness.nonneg {A : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) (x : G) : 0 ≤ h x := by
  by_cases hx0 : x = 0
  · rw [hx0, hh.apply_zero]; exact zero_le_one
  · by_cases hxA : x ∈ A
    · rw [hh.eq_zero_of_mem_of_ne_zero hxA hx0]
    · exact hh.nonneg_of_notMem hxA

/-- Every dual Delsarte witness satisfies $\mathrm{Re}\,\widehat{h}(0) \ge 1$. -/
theorem IsDualDelsarteWitness.one_le_realDftRe_zero {A : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) : 1 ≤ realDftRe h 0 := by
  rw [realDftRe_apply_zero_char, ← hh.apply_zero]
  exact Finset.single_le_sum (fun x _ ↦ hh.nonneg x) (Finset.mem_univ 0)

theorem IsDualDelsarteWitness.anti {A A' : Set G} {h : G → ℝ}
    (hh : IsDualDelsarteWitness A h) (hsub : A' ⊆ A) : IsDualDelsarteWitness A' h :=
  ⟨hh.apply_zero, fun x _ ↦ hh.nonneg x,
    fun _ hx hne ↦ hh.eq_zero_of_mem_of_ne_zero (hsub hx) hne, hh.realDftRe_nonneg⟩

/-! #### Primal Delsarte LP Upper Bound -/

/-- **Delsarte's Fourier-analytic LP upper bound (division-free form)**: if $B \subseteq G$ avoids
differences in $A \subseteq G$ and $f \colon G \to \mathbb{R}$ satisfies $f|_{A^c} \le 0$ and
$\mathrm{Re}\,\widehat{f}(\gamma) \ge 0$ for all $\gamma \in \widehat{G}$, then
$|B|\,\mathrm{Re}\,\widehat{f}(0) \le f(0)\,|G|$. Holds unconditionally without symmetry of $A$
or nonemptiness of $B$. -/
theorem card_mul_realDftRe_zero_le {A : Set G} {B : Finset G} {f : G → ℝ}
    (hB : Finset.IsDifferenceAvoiding A B) (hA : ∀ x, x ∉ A → f x ≤ 0)
    (hft : ∀ γ : AddChar G ℂ, 0 ≤ realDftRe f γ) :
    (B.card : ℝ) * realDftRe f 0 ≤ f 0 * (Fintype.card G : ℝ) := by
  classical
  have hf0 : 0 ≤ f 0 := IsDelsarteWitness.zero_nonneg ⟨hA, hft⟩
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg hf0 (Nat.cast_nonneg _)
  · have hlower :
        realDftRe f 0 * (B.card : ℝ) ^ 2 ≤
          ∑ γ : AddChar G ℂ, realDftRe f γ * ‖∑ b ∈ B, γ b‖ ^ 2 := by
      have hterm0 : realDftRe f 0 * ‖∑ b ∈ B, (0 : AddChar G ℂ) b‖ ^ 2 =
          realDftRe f 0 * (B.card : ℝ) ^ 2 := by simp
      rw [← hterm0]
      exact Finset.single_le_sum
        (f := fun γ : AddChar G ℂ ↦ realDftRe f γ * ‖∑ b ∈ B, γ b‖ ^ 2)
        (fun γ _ ↦ mul_nonneg (hft γ) (sq_nonneg _)) (Finset.mem_univ 0)
    have hupper : ∑ b ∈ B, ∑ b' ∈ B, f (b - b') ≤ (B.card : ℝ) * f 0 := by
      have hrow (b : G) (hb : b ∈ B) : ∑ b' ∈ B, f (b - b') ≤ f 0 := by
        rw [← Finset.add_sum_erase _ _ hb, sub_self]
        have hoff : ∑ b' ∈ B.erase b, f (b - b') ≤ 0 :=
          Finset.sum_nonpos fun b' hb' ↦
            hA (b - b') (hB b hb b' (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb').symm)
        linarith
      calc ∑ b ∈ B, ∑ b' ∈ B, f (b - b')
          ≤ ∑ _b ∈ B, f 0 := Finset.sum_le_sum hrow
        _ = (B.card : ℝ) * f 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hchain :
        realDftRe f 0 * (B.card : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) * ((B.card : ℝ) * f 0) :=
      calc realDftRe f 0 * (B.card : ℝ) ^ 2
          ≤ ∑ γ : AddChar G ℂ, realDftRe f γ * ‖∑ b ∈ B, γ b‖ ^ 2 := hlower
        _ = (Fintype.card G : ℝ) * ∑ b ∈ B, ∑ b' ∈ B, f (b - b') :=
            sum_realDftRe_mul_norm_sq f B
        _ ≤ (Fintype.card G : ℝ) * ((B.card : ℝ) * f 0) :=
            mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (by linarith :
      (B.card : ℝ) * ((B.card : ℝ) * realDftRe f 0) ≤
        (B.card : ℝ) * (f 0 * (Fintype.card G : ℝ))) (Nat.cast_pos.mpr hne.card_pos)

/-- Bundled-witness form of `AddChar.card_mul_realDftRe_zero_le`. -/
theorem IsDelsarteWitness.card_mul_realDftRe_zero_le {A : Set G} {B : Finset G} {f : G → ℝ}
    (hf : IsDelsarteWitness A f) (hB : Finset.IsDifferenceAvoiding A B) :
    (B.card : ℝ) * realDftRe f 0 ≤ f 0 * (Fintype.card G : ℝ) :=
  AddChar.card_mul_realDftRe_zero_le hB (fun _ hx ↦ hf.nonpos_of_notMem hx) hf.realDftRe_nonneg

/-- **Delsarte's Fourier-analytic LP upper bound (division form)**: under the hypotheses of
`AddChar.card_mul_realDftRe_zero_le` together with $\mathrm{Re}\,\widehat{f}(0) > 0$, one has
$|B| \le f(0)\,|G| / \mathrm{Re}\,\widehat{f}(0)$. -/
theorem card_le_mul_card_div_realDftRe_zero {A : Set G} {B : Finset G} {f : G → ℝ}
    (hB : Finset.IsDifferenceAvoiding A B) (hA : ∀ x, x ∉ A → f x ≤ 0)
    (hft : ∀ γ : AddChar G ℂ, 0 ≤ realDftRe f γ) (hpos : 0 < realDftRe f 0) :
    (B.card : ℝ) ≤ f 0 * (Fintype.card G : ℝ) / realDftRe f 0 :=
  (le_div_iff₀ hpos).mpr (card_mul_realDftRe_zero_le hB hA hft)

/-- Bundled-witness form of `AddChar.card_le_mul_card_div_realDftRe_zero`. -/
theorem IsDelsarteWitness.card_le_mul_card_div_realDftRe_zero {A : Set G} {B : Finset G}
    {f : G → ℝ} (hf : IsDelsarteWitness A f) (hB : Finset.IsDifferenceAvoiding A B)
    (hpos : 0 < realDftRe f 0) :
    (B.card : ℝ) ≤ f 0 * (Fintype.card G : ℝ) / realDftRe f 0 :=
  (le_div_iff₀ hpos).mpr (hf.card_mul_realDftRe_zero_le hB)

/-! #### Dual Delsarte LP Lower Bound (Optimality) -/

private lemma realDftRe_zero_mul_le_sum_mul {A : Set G} {f h : G → ℝ}
    (hf : IsDelsarteWitness A f) (hh : IsDualDelsarteWitness A h) :
    realDftRe h 0 * realDftRe f 0 ≤ ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe h γ := by
  rw [mul_comm]
  exact Finset.single_le_sum (f := fun γ : AddChar G ℂ ↦ realDftRe f γ * realDftRe h γ)
    (fun γ _ ↦ mul_nonneg (hf.realDftRe_nonneg γ) (hh.realDftRe_nonneg γ)) (Finset.mem_univ 0)

private lemma sum_mul_le_apply_zero_of_primal_dual {A : Set G} {f h : G → ℝ}
    (hf : IsDelsarteWitness A f) (hh : IsDualDelsarteWitness A h) :
    ∑ x : G, f x * h x ≤ f 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G)), hh.apply_zero, mul_one]
  have hoff : ∑ x ∈ Finset.univ.erase (0 : G), f x * h x ≤ 0 := by
    refine Finset.sum_nonpos fun x hx ↦ ?_
    by_cases hxA : x ∈ A
    · rw [hh.eq_zero_of_mem_of_ne_zero hxA (Finset.ne_of_mem_erase hx), mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hf.nonpos_of_notMem hxA) (hh.nonneg_of_notMem hxA)
  linarith

/-- **Dual Delsarte LP lower bound (division-free form, even dual witness)**: for any primal witness
$f$ and even dual witness $h$ for $A \subseteq G$,
$\mathrm{Re}\,\widehat{h}(0)\,\mathrm{Re}\,\widehat{f}(0) \le f(0)\,|G|$. -/
theorem realDftRe_zero_mul_le_mul_card {A : Set G} {f h : G → ℝ}
    (hf : IsDelsarteWitness A f) (hh : IsDualDelsarteWitness A h)
    (heven : ∀ x : G, h (-x) = h x) :
    realDftRe h 0 * realDftRe f 0 ≤ f 0 * (Fintype.card G : ℝ) :=
  calc realDftRe h 0 * realDftRe f 0
      ≤ ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe h γ :=
        realDftRe_zero_mul_le_sum_mul hf hh
    _ = (Fintype.card G : ℝ) * ∑ x : G, f x * h x :=
        sum_realDftRe_mul_realDftRe_of_even_right f h heven
    _ ≤ (Fintype.card G : ℝ) * f 0 :=
        mul_le_mul_of_nonneg_left (sum_mul_le_apply_zero_of_primal_dual hf hh) (Nat.cast_nonneg _)
    _ = f 0 * (Fintype.card G : ℝ) := mul_comm _ _

/-- **Dual Delsarte LP lower bound (division form, even dual witness)**: for any primal witness $f$
with $\mathrm{Re}\,\widehat{f}(0) > 0$ and even dual witness $h$ for $A \subseteq G$,
$\mathrm{Re}\,\widehat{h}(0) \le f(0)\,|G| / \mathrm{Re}\,\widehat{f}(0)$. -/
theorem le_mul_card_div_realDftRe_zero_of_dual {A : Set G} {f h : G → ℝ}
    (hf : IsDelsarteWitness A f) (hh : IsDualDelsarteWitness A h)
    (heven : ∀ x : G, h (-x) = h x) (hpos : 0 < realDftRe f 0) :
    realDftRe h 0 ≤ f 0 * (Fintype.card G : ℝ) / realDftRe f 0 :=
  (le_div_iff₀ hpos).mpr (realDftRe_zero_mul_le_mul_card hf hh heven)

/-- **Dual Delsarte LP lower bound (division-free form, even primal witness)**: for any even primal
witness $f$ and dual witness $h$ for $A \subseteq G$,
$\mathrm{Re}\,\widehat{h}(0)\,\mathrm{Re}\,\widehat{f}(0) \le f(0)\,|G|$. -/
theorem realDftRe_zero_mul_le_mul_card_of_even_primal {A : Set G} {f h : G → ℝ}
    (hf : IsDelsarteWitness A f) (hh : IsDualDelsarteWitness A h)
    (heven : ∀ x : G, f (-x) = f x) :
    realDftRe h 0 * realDftRe f 0 ≤ f 0 * (Fintype.card G : ℝ) :=
  calc realDftRe h 0 * realDftRe f 0
      ≤ ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe h γ :=
        realDftRe_zero_mul_le_sum_mul hf hh
    _ = (Fintype.card G : ℝ) * ∑ x : G, f x * h x :=
        sum_realDftRe_mul_realDftRe_of_even_left f h heven
    _ ≤ (Fintype.card G : ℝ) * f 0 :=
        mul_le_mul_of_nonneg_left (sum_mul_le_apply_zero_of_primal_dual hf hh) (Nat.cast_nonneg _)
    _ = f 0 * (Fintype.card G : ℝ) := mul_comm _ _

/-- **Dual Delsarte LP lower bound (division form, even primal witness)**: for any even primal
witness $f$ with $\mathrm{Re}\,\widehat{f}(0) > 0$ and dual witness $h$ for $A \subseteq G$,
$\mathrm{Re}\,\widehat{h}(0) \le f(0)\,|G| / \mathrm{Re}\,\widehat{f}(0)$. -/
theorem le_mul_card_div_realDftRe_zero_of_even_primal {A : Set G} {f h : G → ℝ}
    (hf : IsDelsarteWitness A f) (hh : IsDualDelsarteWitness A h)
    (heven : ∀ x : G, f (-x) = f x) (hpos : 0 < realDftRe f 0) :
    realDftRe h 0 ≤ f 0 * (Fintype.card G : ℝ) / realDftRe f 0 :=
  (le_div_iff₀ hpos).mpr (realDftRe_zero_mul_le_mul_card_of_even_primal hf hh heven)

/-- **Dual Delsarte LP lower bound (division-free form, negation-closed forbidden set)**: when $A$
is closed under negation, neither $f$ nor $h$ need be even:
$\mathrm{Re}\,\widehat{h}(0)\,\mathrm{Re}\,\widehat{f}(0) \le f(0)\,|G|$. -/
theorem IsDualDelsarteWitness.realDftRe_zero_mul_le_mul_card_of_neg_mem {A : Set G}
    {f h : G → ℝ} (hh : IsDualDelsarteWitness A h) (hf : IsDelsarteWitness A f)
    (hA : ∀ x ∈ A, -x ∈ A) :
    realDftRe h 0 * realDftRe f 0 ≤ f 0 * (Fintype.card G : ℝ) := by
  classical
  have hupper : ∑ x : G, (f x + f (-x)) * h x ≤ 2 * f 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G)), neg_zero, hh.apply_zero, mul_one]
    have hoff : ∑ x ∈ Finset.univ.erase (0 : G), (f x + f (-x)) * h x ≤ 0 := by
      refine Finset.sum_nonpos fun x hx ↦ ?_
      by_cases hxA : x ∈ A
      · rw [hh.eq_zero_of_mem_of_ne_zero hxA (Finset.ne_of_mem_erase hx), mul_zero]
      · have hnegxA : -x ∉ A := fun hmem ↦ hxA (by simpa using hA (-x) hmem)
        exact mul_nonpos_of_nonpos_of_nonneg
          (add_nonpos (hf.nonpos_of_notMem hxA) (hf.nonpos_of_notMem hnegxA))
          (hh.nonneg_of_notMem hxA)
    linarith
  calc realDftRe h 0 * realDftRe f 0
      ≤ ∑ γ : AddChar G ℂ, realDftRe f γ * realDftRe h γ :=
        realDftRe_zero_mul_le_sum_mul hf hh
    _ = (Fintype.card G : ℝ) / 2 * ∑ x : G, (f x + f (-x)) * h x :=
        sum_realDftRe_mul_realDftRe f h
    _ ≤ (Fintype.card G : ℝ) / 2 * (2 * f 0) := mul_le_mul_of_nonneg_left hupper (by positivity)
    _ = f 0 * (Fintype.card G : ℝ) := by ring

/-- **Dual Delsarte LP lower bound (division form, negation-closed forbidden set)**: when $A$ is
closed under negation and $\mathrm{Re}\,\widehat{f}(0) > 0$,
$\mathrm{Re}\,\widehat{h}(0) \le f(0)\,|G| / \mathrm{Re}\,\widehat{f}(0)$. -/
theorem IsDualDelsarteWitness.le_mul_card_div_realDftRe_zero_of_neg_mem {A : Set G}
    {f h : G → ℝ} (hh : IsDualDelsarteWitness A h) (hf : IsDelsarteWitness A f)
    (hA : ∀ x ∈ A, -x ∈ A) (hpos : 0 < realDftRe f 0) :
    realDftRe h 0 ≤ f 0 * (Fintype.card G : ℝ) / realDftRe f 0 :=
  (le_div_iff₀ hpos).mpr (hh.realDftRe_zero_mul_le_mul_card_of_neg_mem hf hA)

end DelsarteLP

/-! ### Nontrivial Witnesses and Tight Primal–Dual Saturation on $\mathbb{Z}/4\mathbb{Z}$ -/

section ZModFourWitnesses

/-- Primal Delsarte LP witness $f = \mathbf{1}_{\{0, 2\}}$ on $\mathbb{Z}/4\mathbb{Z}$ for
$A = \{0, 2\}$ (where both $A \setminus \{0\} = \{2\}$ and $A^c = \{1, 3\}$ are nonempty). -/
def zmodFourPrimalWitness (x : ZMod 4) : ℝ :=
  if x = 0 ∨ x = 2 then 1 else 0

theorem zmodFourPrimalWitness_def :
    zmodFourPrimalWitness = fun x : ZMod 4 ↦ if x = 0 ∨ x = 2 then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem zmodFourPrimalWitness_apply (x : ZMod 4) :
    zmodFourPrimalWitness x = if x = 0 ∨ x = 2 then 1 else 0 := by rfl

/-- Dual Delsarte LP witness $h \colon \mathbb{Z}/4\mathbb{Z} \to \mathbb{R}$ for $A = \{0, 2\}$,
defined by $h(0) = 1$, $h(2) = 0$, and $h(1) = h(3) = 1/2$. -/
noncomputable def zmodFourDualWitness (x : ZMod 4) : ℝ :=
  if x = 0 then 1 else if x = 2 then 0 else (1 : ℝ) / 2

theorem zmodFourDualWitness_def :
    zmodFourDualWitness =
      fun x : ZMod 4 ↦ if x = 0 then (1 : ℝ) else if x = 2 then 0 else (1 : ℝ) / 2 := by rfl

@[simp, grind =] theorem zmodFourDualWitness_apply (x : ZMod 4) :
    zmodFourDualWitness x = if x = 0 then 1 else if x = 2 then 0 else (1 : ℝ) / 2 := by rfl

private lemma zmodFour_ne_01 : (0 : ZMod 4) ≠ 1 := by decide

private lemma zmodFour_ne_02 : (0 : ZMod 4) ≠ 2 := by decide

private lemma zmodFour_ne_03 : (0 : ZMod 4) ≠ 3 := by decide

private lemma zmodFour_ne_12 : (1 : ZMod 4) ≠ 2 := by decide

private lemma zmodFour_ne_13 : (1 : ZMod 4) ≠ 3 := by decide

private lemma zmodFour_ne_23 : (2 : ZMod 4) ≠ 3 := by decide

private lemma sum_zmodFour {M : Type*} [AddCommMonoid M] (g : ZMod 4 → M) :
    ∑ x : ZMod 4, g x = g 0 + g 1 + g 2 + g 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by simp [zmodFour_ne_01, zmodFour_ne_02, zmodFour_ne_03]),
    Finset.sum_insert (by simp [zmodFour_ne_12, zmodFour_ne_13]),
    Finset.sum_insert (by simp [zmodFour_ne_23]), Finset.sum_singleton, add_assoc, add_assoc]

private lemma zmodFour_neg_eq_two_iff (x : ZMod 4) : -x = 2 ↔ x = 2 := by
  have hneg2 : -(2 : ZMod 4) = 2 := by decide
  exact ⟨fun h ↦ by rw [← neg_neg x, h, hneg2], fun h ↦ by rw [h, hneg2]⟩

theorem zmodFourPrimalWitness_even (x : ZMod 4) :
    zmodFourPrimalWitness (-x) = zmodFourPrimalWitness x := by
  simp only [zmodFourPrimalWitness_apply, neg_eq_zero, zmodFour_neg_eq_two_iff]

theorem zmodFourDualWitness_even (x : ZMod 4) :
    zmodFourDualWitness (-x) = zmodFourDualWitness x := by
  simp only [zmodFourDualWitness_apply, neg_eq_zero, zmodFour_neg_eq_two_iff]

/-- Positive nontrivial witness: `zmodFourPrimalWitness` is a real-spectrum Delsarte witness for
$\{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$. -/
theorem isRealDelsarteWitness_zmodFourPrimalWitness :
    IsRealDelsarteWitness ({0, 2} : Set (ZMod 4)) zmodFourPrimalWitness := by
  refine (isRealDelsarteWitness_iff_isDelsarteWitness_of_even zmodFourPrimalWitness_even).mpr
    ⟨fun x hx ↦ ?_, fun γ ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    simp [zmodFourPrimalWitness_apply, hx.1, hx.2]
  · rw [realDftRe_apply, realDft_apply, sum_zmodFour]
    have hval :
        γ 0 * (zmodFourPrimalWitness 0 : ℂ) + γ 1 * (zmodFourPrimalWitness 1 : ℂ) +
          γ 2 * (zmodFourPrimalWitness 2 : ℂ) + γ 3 * (zmodFourPrimalWitness 3 : ℂ) =
          1 + γ 2 := by
      simp [zmodFourPrimalWitness_apply, zmodFour_ne_01.symm, zmodFour_ne_12,
        zmodFour_ne_03.symm, zmodFour_ne_23.symm]
    rw [hval]
    have hsq : (γ 2) ^ 2 = 1 := by
      rw [sq, ← map_add_eq_mul, show (2 : ZMod 4) + 2 = 0 by decide, map_zero_eq_one]
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num

/-- Positive nontrivial witness: `zmodFourPrimalWitness` is a primal Delsarte witness for
$\{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$. -/
theorem isDelsarteWitness_zmodFourPrimalWitness :
    IsDelsarteWitness ({0, 2} : Set (ZMod 4)) zmodFourPrimalWitness :=
  isRealDelsarteWitness_zmodFourPrimalWitness.isDelsarteWitness

/-- Negative nontrivial witness: constant $1$ fails `IsDelsarteWitness` for $\{0, 2\}$. -/
theorem not_isDelsarteWitness_const_one_zmodFour :
    ¬ IsDelsarteWitness ({0, 2} : Set (ZMod 4)) (fun _ ↦ 1) := fun hf ↦ by
  have hle := hf.nonpos_of_notMem (x := 1) (by simp [zmodFour_ne_01.symm, zmodFour_ne_12])
  linarith

/-- Negative nontrivial witness: constant $1$ fails `IsRealDelsarteWitness` for $\{0, 2\}$. -/
theorem not_isRealDelsarteWitness_const_one_zmodFour :
    ¬ IsRealDelsarteWitness ({0, 2} : Set (ZMod 4)) (fun _ ↦ 1) :=
  fun hf ↦ not_isDelsarteWitness_const_one_zmodFour hf.isDelsarteWitness

/-- Negative nontrivial witness: $-\delta_0$ satisfies $f|_{A^c} \le 0$ yet fails Fourier
nonnegativity at the trivial character. -/
theorem not_isDelsarteWitness_neg_delta_zmodFour :
    ¬ IsDelsarteWitness ({0, 2} : Set (ZMod 4)) (fun x : ZMod 4 ↦ if x = 0 then -1 else 0) := by
  intro hf
  have h0 := hf.realDftRe_nonneg 0
  rw [realDftRe_apply_zero_char, sum_zmodFour] at h0
  simp only [↓reduceIte, zmodFour_ne_01.symm, zmodFour_ne_02.symm, zmodFour_ne_03.symm,
    add_zero] at h0
  linarith

/-- Positive nontrivial witness: `zmodFourDualWitness` is a dual Delsarte witness for
$\{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$. -/
theorem isDualDelsarteWitness_zmodFourDualWitness :
    IsDualDelsarteWitness ({0, 2} : Set (ZMod 4)) zmodFourDualWitness := by
  refine ⟨by simp [zmodFourDualWitness_apply], fun x hx ↦ ?_,
    fun x hx hne ↦ ?_, fun γ ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    simp only [zmodFourDualWitness_apply, hx.1, hx.2, ↓reduceIte]; positivity
  · rcases Set.mem_insert_iff.mp hx with rfl | hx2
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.mp hx2]; simp [zmodFourDualWitness_apply, zmodFour_ne_02.symm]
  · rw [realDftRe_eq_sum_re_mul, sum_zmodFour]
    have hre3 : (γ 3).re = (γ 1).re := by
      rw [show (3 : ZMod 4) = -(1 : ZMod 4) by decide,
        map_neg_eq_inv, inv_apply_eq_conj, Complex.conj_re]
    simp only [zmodFourDualWitness_apply, ↓reduceIte, zmodFour_ne_01.symm, zmodFour_ne_12,
      zmodFour_ne_02.symm, zmodFour_ne_03.symm, zmodFour_ne_23.symm,
      map_zero_eq_one, Complex.one_re, mul_one, mul_zero, add_zero, hre3]
    have hge : -1 ≤ (γ 1).re :=
      (abs_le.mp (by simpa [γ.norm_apply] using Complex.abs_re_le_norm (γ 1))).1
    linarith

/-- Negative nontrivial witness: `zmodFourPrimalWitness` is not a dual Delsarte witness for
$\{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$ because $f(2) = 1 \neq 0$. -/
theorem not_isDualDelsarteWitness_zmodFourPrimalWitness :
    ¬ IsDualDelsarteWitness ({0, 2} : Set (ZMod 4)) zmodFourPrimalWitness := fun hh ↦ by
  have hzero := hh.eq_zero_of_mem_of_ne_zero (x := 2) (by simp) zmodFour_ne_02.symm
  simp [zmodFourPrimalWitness_apply] at hzero

theorem realDftRe_zmodFourPrimalWitness_zero : realDftRe zmodFourPrimalWitness 0 = 2 := by
  rw [realDftRe_apply_zero_char, sum_zmodFour]
  simp [zmodFourPrimalWitness_apply, zmodFour_ne_01.symm, zmodFour_ne_12,
    zmodFour_ne_03.symm, zmodFour_ne_23.symm]; norm_num

theorem realDftRe_zmodFourDualWitness_zero : realDftRe zmodFourDualWitness 0 = 2 := by
  rw [realDftRe_apply_zero_char, sum_zmodFour]
  simp [zmodFourDualWitness_apply, zmodFour_ne_01.symm, zmodFour_ne_12,
    zmodFour_ne_02.symm, zmodFour_ne_03.symm, zmodFour_ne_23.symm]; norm_num

/-- Exact primal–dual–combinatorial saturation on $\mathbb{Z}/4\mathbb{Z}$ for $A = \{0, 2\}$:
the difference-avoiding set $B = \{0, 1\}$, primal witness `zmodFourPrimalWitness`, and dual
witness `zmodFourDualWitness` all achieve the value $2$. -/
theorem zmodFour_delsarte_tight :
    (({0, 1} : Finset (ZMod 4)).card : ℝ) =
        zmodFourPrimalWitness 0 * (Fintype.card (ZMod 4) : ℝ) /
          realDftRe zmodFourPrimalWitness 0 ∧
      realDftRe zmodFourDualWitness 0 =
        zmodFourPrimalWitness 0 * (Fintype.card (ZMod 4) : ℝ) /
          realDftRe zmodFourPrimalWitness 0 := by
  have hcardB : ({0, 1} : Finset (ZMod 4)).card = 2 := by decide
  rw [hcardB, realDftRe_zmodFourPrimalWitness_zero, realDftRe_zmodFourDualWitness_zero,
    ZMod.card, zmodFourPrimalWitness_apply]
  norm_num

end ZModFourWitnesses

end AddChar
