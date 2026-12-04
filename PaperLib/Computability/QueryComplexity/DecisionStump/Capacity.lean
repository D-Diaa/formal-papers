module

public import PaperLib.Computability.QueryComplexity.DecisionStump.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic and Affine Capacity of Binary Decision-Stump Dictionaries

This module characterizes the algebraic and affine geometry of binary decision-stump dictionaries
$\mathcal{D}(S) = \{0, 1, c_1, \dots, c_n, 1 + c_1, \dots, 1 + c_n\}$ on subsets
$S \subseteq \mathbb{F}_2^n$:

1. **Pairwise XOR characterization**
   (`PaperLib.QueryComplexity.pairXor_mem_stumpDict_iff_exhaust_dual`,
   `PaperLib.QueryComplexity.finrank_le_log_of_pairXor_mem_stumpDict`,
   `PaperLib.QueryComplexity.affineHull_pairXor_mem_stumpDict`): for nonempty
   $S \subseteq \mathbb{F}_2^n$ with reference $x^0 \in S$ and span
   $V = \mathrm{span}_{\mathbb{F}_2}\{x + x^0 : x \in S\}$, every pairwise XOR $x_i + x_j$ lies in
   $\mathcal{D}(S)$ if and only if $\{0\} \cup \{c_i|_V\}$ exhausts $V^*$; in this case
   $\dim_{\mathbb{F}_2} V \le \lfloor \log_2(n + 1) \rfloor$ and the entire affine hull
   $x^0 + V$ also supports every pairwise XOR.
2. **Four-way universality and affine-independence equivalence**
   (`PaperLib.QueryComplexity.stumpDict_universal_tfae`): on nonempty $S \subseteq \mathbb{F}_2^n$,
   supporting all binary pair gates, supporting all pairwise XOR and AND gates, realizing every
   function $S \to \mathbb{F}_2$ ($\mathcal{D}(S) = \mathrm{univ}$), and combining pairwise-XOR
   feasibility with affine independence of $S$ over $\mathbb{F}_2$ are mutually equivalent.
3. **Binary-stump shattering capacity**
   (`PaperLib.QueryComplexity.ncard_le_one_add_log_of_stumpDict_eq_univ`): any
   $S \subseteq \mathbb{F}_2^n$ with $\mathcal{D}(S) = (S \to \mathbb{F}_2)$ satisfies
   $|S| \le 1 + \lfloor \log_2(n + 1) \rfloor$.

## Main definitions

- `PaperLib.QueryComplexity.spanSubspace`, `PaperLib.QueryComplexity.coordDual`: translated
  $\mathbb{F}_2$-linear span subspace and coordinate dual linear functionals.

## Main results

- `PaperLib.QueryComplexity.pairXor_mem_stumpDict_iff_exhaust_dual`,
  `PaperLib.QueryComplexity.finrank_le_log_of_pairXor_mem_stumpDict`,
  `PaperLib.QueryComplexity.affineHull_pairXor_mem_stumpDict`: dual-exhaustion characterization,
  logarithmic rank bound, and affine-hull closure for pairwise XOR realization.
- `PaperLib.QueryComplexity.stumpDict_universal_tfae`: four-way equivalence for universal
  binary decision-stump dictionaries.
- `PaperLib.QueryComplexity.ncard_le_one_add_log_of_stumpDict_eq_univ`: binary decision-stump
  shattering capacity bound $|S| \le 1 + \lfloor \log_2(n + 1) \rfloor$.
- `PaperLib.QueryComplexity.exists_fin_three_stumpDict_univ`,
  `PaperLib.QueryComplexity.exists_fin_three_xor_feasible_not_stumpDict_univ`: sharp positive and
  negative separation witnesses on $\mathbb{F}_2^3$.

## References

- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  `doi:10.1017/CBO9781139814782`.
- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014, `doi:10.1017/CBO9781107298019`.
- S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer,
  Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.
- O. T. Yildiz, "VC-Dimension of Univariate Decision Trees", *IEEE Transactions on Neural Networks
  and Learning Systems*, 26(2):378–387, 2015.
-/

public section

namespace PaperLib.QueryComplexity

section AlgebraicStructure

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-- Linear subspace $V = \mathrm{span}_{\mathbb{F}_2}\{x + x^0 : x \in S\} \subseteq \mathbb{F}_2^n$
associated with $S \subseteq \mathbb{F}_2^n$ and reference vector $x^0$. -/
@[expose] def spanSubspace {n : ℕ} (S : Set (Fin n → ZMod 2)) (x₀ : Fin n → ZMod 2) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ x ∈ S, v = x + x₀}

/-- Definitional unfolding of `PaperLib.QueryComplexity.spanSubspace`. -/
lemma spanSubspace_def {n : ℕ} (S : Set (Fin n → ZMod 2)) (x₀ : Fin n → ZMod 2) :
    spanSubspace S x₀ = Submodule.span (ZMod 2) {v | ∃ x ∈ S, v = x + x₀} := rfl

/-- For any $x \in S$, the shifted vector $x + x^0$ belongs to `spanSubspace S x₀`. -/
lemma add_mem_spanSubspace {n : ℕ} {S : Set (Fin n → ZMod 2)} {x₀ x : Fin n → ZMod 2}
    (hx : x ∈ S) : x + x₀ ∈ spanSubspace S x₀ :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- Restriction of the $i$-th coordinate projection to a submodule $V \subseteq \mathbb{F}_2^n$. -/
@[expose] def coordDual {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    Module.Dual (ZMod 2) V :=
  (LinearMap.proj i).comp V.subtype

/-- Definitional unfolding of `PaperLib.QueryComplexity.coordDual`. -/
lemma coordDual_def {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    coordDual V i = (LinearMap.proj i).comp V.subtype := rfl

/-- Pointwise evaluation of `PaperLib.QueryComplexity.coordDual`. -/
@[simp, grind =]
lemma coordDual_apply {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) (v : V) :
    coordDual V i v = v.1 i := rfl

private lemma dual_eq_sum_coordDual {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (φ : Module.Dual (ZMod 2) V) :
    ∃ s : Finset (Fin n), φ = ∑ i ∈ s, coordDual V i := by
  classical
  let φ' : ↥V →ₗ[ZMod 2] ZMod 2 := φ
  obtain ⟨f, hf⟩ := φ'.exists_extend
  refine ⟨Finset.univ.filter fun i ↦ f (Pi.single i 1) = 1, ?_⟩
  ext ⟨v, hv⟩
  have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Pi.single_apply]
  have hfv : f v = ∑ i : Fin n, v i * f (Pi.single i 1) := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hcomp : φ ⟨v, hv⟩ = f v := by
    have := LinearMap.congr_fun hf ⟨v, hv⟩
    simpa using this.symm
  rw [hcomp, hfv, LinearMap.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (f (Pi.single i 1)) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Pairwise XOR dual-exhaustion characterization**: on nonempty $S \subseteq \mathbb{F}_2^n$
with $x^0 \in S$ and $V = \mathrm{span}_{\mathbb{F}_2}\{x + x^0 : x \in S\}$, every pairwise XOR
$x_i + x_j$ belongs to $\mathcal{D}(S)$ if and only if $\{0\} \cup \{c_i|_V\}$ exhausts $V^*$. -/
theorem pairXor_mem_stumpDict_iff_exhaust_dual {n : ℕ} {S : Set (Fin n → ZMod 2)}
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ S) :
    (∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) ↔
      ∀ φ : Module.Dual (ZMod 2) (spanSubspace S x₀),
        φ = 0 ∨ ∃ i : Fin n, φ = coordDual (spanSubspace S x₀) i := by
  set V := spanSubspace S x₀
  refine ⟨fun hxor ↦ ?_, fun hexh i j ↦ ?_⟩
  · let E : Set (Module.Dual (ZMod 2) V) := {φ | φ = 0 ∨ ∃ i : Fin n, φ = coordDual V i}
    have hE_add : ∀ φ₁ ∈ E, ∀ φ₂ ∈ E, φ₁ + φ₂ ∈ E := by
      rintro φ₁ (rfl | ⟨i, rfl⟩) φ₂ h2
      · simpa using h2
      · rcases h2 with rfl | ⟨j, rfl⟩
        · exact Or.inr ⟨i, by simp⟩
        · rcases hxor i j with ⟨c, hc⟩ | ⟨a, c, hac⟩
          · refine Or.inl ?_
            have hc0 : x₀ i + x₀ j = c :=
              congrArg (fun f : S → ZMod 2 ↦ f ⟨x₀, hx₀⟩) hc
            have hvanish : ∀ v ∈ V, (v : Fin n → ZMod 2) i + v j = 0 := by
              intro v hv
              induction hv using Submodule.span_induction with
              | mem u hu =>
                  rcases hu with ⟨x, hx, rfl⟩
                  have hcx : x i + x j = c :=
                    congrArg (fun f : S → ZMod 2 ↦ f ⟨x, hx⟩) hc
                  calc (x + x₀) i + (x + x₀) j = (x i + x j) + (x₀ i + x₀ j) := by
                        simp [Pi.add_apply]; ring
                    _ = c + c := by rw [hcx, hc0]
                    _ = 0 := zmod2_add_self c
              | zero => simp
              | add u w _ _ ihu ihw =>
                  calc (u + w) i + (u + w) j = (u i + u j) + (w i + w j) := by
                        simp [Pi.add_apply]; ring
                    _ = 0 + 0 := by rw [ihu, ihw]
                    _ = 0 := add_zero 0
              | smul r u _ ihu =>
                  calc (r • u) i + (r • u) j = r * (u i + u j) := by
                        simp [Pi.smul_apply, smul_eq_mul]; ring
                    _ = r * 0 := by rw [ihu]
                    _ = 0 := mul_zero r
            ext ⟨v, hv⟩
            simpa using hvanish v hv
          · refine Or.inr ⟨a, ?_⟩
            have hc0 : x₀ i + x₀ j = x₀ a + c :=
              congrArg (fun f : S → ZMod 2 ↦ f ⟨x₀, hx₀⟩) hac
            have heq : ∀ v ∈ V, (v : Fin n → ZMod 2) i + v j = v a := by
              intro v hv
              induction hv using Submodule.span_induction with
              | mem u hu =>
                  rcases hu with ⟨x, hx, rfl⟩
                  have hcx : x i + x j = x a + c :=
                    congrArg (fun f : S → ZMod 2 ↦ f ⟨x, hx⟩) hac
                  calc (x + x₀) i + (x + x₀) j = (x i + x j) + (x₀ i + x₀ j) := by
                        simp [Pi.add_apply]; ring
                    _ = (x a + c) + (x₀ a + c) := by rw [hcx, hc0]
                    _ = (x a + x₀ a) + (c + c) := by ring
                    _ = (x + x₀) a := by rw [zmod2_add_self, add_zero]; rfl
              | zero => simp
              | add u w _ _ ihu ihw =>
                  calc (u + w) i + (u + w) j = (u i + u j) + (w i + w j) := by
                        simp [Pi.add_apply]; ring
                    _ = u a + w a := by rw [ihu, ihw]
                    _ = (u + w) a := rfl
              | smul r u _ ihu =>
                  calc (r • u) i + (r • u) j = r * (u i + u j) := by
                        simp [Pi.smul_apply, smul_eq_mul]; ring
                    _ = r * u a := by rw [ihu]
                    _ = (r • u) a := rfl
            ext ⟨v, hv⟩
            simpa using heq v hv
    intro φ
    obtain ⟨s, rfl⟩ := dual_eq_sum_coordDual V φ
    induction s using Finset.induction with
    | empty => exact Or.inl rfl
    | @insert i s his ih =>
        rw [Finset.sum_insert his]
        exact hE_add (coordDual V i) (Or.inr ⟨i, rfl⟩) (∑ j ∈ s, coordDual V j) ih
  · rcases hexh (coordDual V i + coordDual V j) with h0 | ⟨a, ha⟩
    · refine Or.inl ⟨x₀ i + x₀ j, funext fun ⟨x, hx⟩ ↦ ?_⟩
      have hv := LinearMap.congr_fun h0 ⟨x + x₀, add_mem_spanSubspace hx⟩
      simp only [LinearMap.add_apply, coordDual_apply, Pi.add_apply, LinearMap.zero_apply] at hv
      have h1 : x i + x j = (x i + x₀ i + (x j + x₀ j)) + (x₀ i + x₀ j) := by
        calc x i + x j = (x i + x j) + (x₀ i + x₀ i) + (x₀ j + x₀ j) := by
              rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
          _ = (x i + x₀ i + (x j + x₀ j)) + (x₀ i + x₀ j) := by ring
      rw [h1, hv, zero_add]
    · refine Or.inr ⟨a, x₀ i + x₀ j + x₀ a, funext fun ⟨x, hx⟩ ↦ ?_⟩
      have hv := LinearMap.congr_fun ha ⟨x + x₀, add_mem_spanSubspace hx⟩
      simp only [LinearMap.add_apply, coordDual_apply, Pi.add_apply] at hv
      calc x i + x j = (x i + x₀ i + (x j + x₀ j)) + (x₀ i + x₀ j) := by
            calc x i + x j = (x i + x j) + (x₀ i + x₀ i) + (x₀ j + x₀ j) := by
                  rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = (x i + x₀ i + (x j + x₀ j)) + (x₀ i + x₀ j) := by ring
        _ = (x a + x₀ a) + (x₀ i + x₀ j) := by rw [hv]
        _ = x a + (x₀ i + x₀ j + x₀ a) := by ring

/-- **Dimension bound for XOR-feasible cells**: if $S \subseteq \mathbb{F}_2^n$ is nonempty with
$x^0 \in S$ and supports all pairwise XORs in $\mathcal{D}(S)$, then
$\dim_{\mathbb{F}_2} \mathrm{span}\{x + x^0 : x \in S\} \le \lfloor \log_2(n + 1) \rfloor$. -/
theorem finrank_le_log_of_pairXor_mem_stumpDict {n : ℕ} {S : Set (Fin n → ZMod 2)}
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ S)
    (hxor : ∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) :
    Module.finrank (ZMod 2) (spanSubspace S x₀) ≤ Nat.log 2 (n + 1) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set V := spanSubspace S x₀
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  have hexh := (pairXor_mem_stumpDict_iff_exhaust_dual hx₀).1 hxor
  let g : Option (Fin n) → Module.Dual (ZMod 2) V := Option.elim' 0 (coordDual V)
  have hsurj : Function.Surjective g := by
    intro φ
    rcases hexh φ with rfl | ⟨i, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  have hcard_le : Fintype.card (Module.Dual (ZMod 2) V) ≤ Fintype.card (Option (Fin n)) :=
    Fintype.card_le_of_surjective g hsurj
  rw [Fintype.card_option, Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, Subspace.dual_finrank_eq] at hcard_le
  exact Nat.le_log_of_pow_le (by norm_num) hcard_le

/-- **Affine-hull closure of XOR feasibility**: if nonempty $S \subseteq \mathbb{F}_2^n$ supports
all pairwise XORs in $\mathcal{D}(S)$, then its entire affine hull $x^0 + V$ also supports all
pairwise XORs in $\mathcal{D}(x^0 + V)$. -/
theorem affineHull_pairXor_mem_stumpDict {n : ℕ} {S : Set (Fin n → ZMod 2)}
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ S)
    (hxor : ∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) :
    ∀ i j : Fin n,
      (fun x : ({y | y + x₀ ∈ spanSubspace S x₀} : Set (Fin n → ZMod 2)) ↦ x.1 i + x.1 j) ∈
        stumpDict {y | y + x₀ ∈ spanSubspace S x₀} := by
  let S_aff : Set (Fin n → ZMod 2) := {y | y + x₀ ∈ spanSubspace S x₀}
  change ∀ i j : Fin n, (fun x : S_aff ↦ x.1 i + x.1 j) ∈ stumpDict S_aff
  have hx₀_aff : x₀ ∈ S_aff := by
    have h0 : x₀ + x₀ = 0 := funext fun i ↦ zmod2_add_self (x₀ i)
    change x₀ + x₀ ∈ spanSubspace S x₀
    rw [h0]
    exact Submodule.zero_mem _
  have hspan_eq : spanSubspace S_aff x₀ = spanSubspace S x₀ := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro v ⟨x, hx, rfl⟩
      exact hx
    · refine Submodule.span_le.2 ?_
      rintro v ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨x, add_mem_spanSubspace hx, rfl⟩
  rw [pairXor_mem_stumpDict_iff_exhaust_dual hx₀_aff]
  have hexh := (pairXor_mem_stumpDict_iff_exhaust_dual hx₀).1 hxor
  intro φ
  let ι : spanSubspace S x₀ →ₗ[ZMod 2] spanSubspace S_aff x₀ :=
    Submodule.inclusion hspan_eq.ge
  rcases hexh (φ.comp ι) with h0 | ⟨i, hi⟩
  · left
    ext v
    have hv' : v = ι ⟨v.1, hspan_eq.le v.2⟩ := rfl
    rw [hv']
    exact LinearMap.congr_fun h0 ⟨v.1, hspan_eq.le v.2⟩
  · right
    refine ⟨i, ?_⟩
    ext v
    have hv' : v = ι ⟨v.1, hspan_eq.le v.2⟩ := rfl
    rw [hv']
    exact LinearMap.congr_fun hi ⟨v.1, hspan_eq.le v.2⟩

private lemma add_mem_stumpDict_of_pairXor {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hxor : ∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S)
    {f g : S → ZMod 2} (hf : f ∈ stumpDict S) (hg : g ∈ stumpDict S) :
    f + g ∈ stumpDict S := by
  rcases hf with ⟨a, rfl⟩ | ⟨i, a, rfl⟩ <;> rcases hg with ⟨b, rfl⟩ | ⟨j, b, rfl⟩
  · exact Or.inl ⟨a + b, rfl⟩
  · exact Or.inr ⟨j, a + b, by ext x; simp; ring⟩
  · exact Or.inr ⟨i, a + b, by ext x; simp; ring⟩
  · have hsum : (fun x : S ↦ x.1 i + x.1 j) + (fun _ : S ↦ a + b) =
        (fun x : S ↦ x.1 i + a) + (fun x : S ↦ x.1 j + b) := by
      ext x; simp; ring
    rw [← hsum]
    rcases hxor i j with ⟨c, hc⟩ | ⟨k, c, hc⟩
    · rw [hc]; exact Or.inl ⟨c + (a + b), rfl⟩
    · rw [hc]; exact Or.inr ⟨k, c + (a + b), by ext x; simp; ring⟩

private lemma mul_mem_stumpDict_of_pairXor_and {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hxor : ∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S)
    (hand : ∀ i j : Fin n, (fun x : S ↦ x.1 i * x.1 j) ∈ stumpDict S)
    {f g : S → ZMod 2} (hf : f ∈ stumpDict S) (hg : g ∈ stumpDict S) :
    f * g ∈ stumpDict S := by
  have hmul_const : ∀ (a : ZMod 2) {h : S → ZMod 2}, h ∈ stumpDict S →
      (fun x : S ↦ a * h x) ∈ stumpDict S := by
    intro a h hh
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hz2 a with rfl | rfl
    · simp only [zero_mul]
      exact zero_mem_stumpDict S
    · simp only [one_mul]
      exact hh
  rcases hf with ⟨a, rfl⟩ | ⟨i, a, rfl⟩ <;> rcases hg with ⟨b, rfl⟩ | ⟨j, b, rfl⟩
  · exact Or.inl ⟨a * b, rfl⟩
  · exact hmul_const a (Or.inr ⟨j, b, rfl⟩)
  · have hcomm : ((fun x : S ↦ x.1 i + a) * fun _ : S ↦ b) =
        fun x : S ↦ b * (x.1 i + a) := by
      ext x; simp [mul_comm]
    rw [hcomm]
    exact hmul_const b (Or.inr ⟨i, a, rfl⟩)
  · have hexp : ((fun x : S ↦ x.1 i + a) * fun x : S ↦ x.1 j + b) =
        (fun x : S ↦ x.1 i * x.1 j) +
          ((fun x : S ↦ b * x.1 i) + ((fun x : S ↦ a * x.1 j) + fun _ : S ↦ a * b)) := by
      ext x; simp; ring
    rw [hexp]
    refine add_mem_stumpDict_of_pairXor hxor (hand i j)
      (add_mem_stumpDict_of_pairXor hxor (hmul_const b (coord_mem_stumpDict S i))
        (add_mem_stumpDict_of_pairXor hxor (hmul_const a (coord_mem_stumpDict S j))
          (const_mem_stumpDict S (a * b))))

private lemma singleton_indicator_mem_stumpDict {n : ℕ} {S : Set (Fin n → ZMod 2)}
    (hxor : ∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S)
    (hand : ∀ i j : Fin n, (fun x : S ↦ x.1 i * x.1 j) ∈ stumpDict S)
    (u : S) :
    (fun x : S ↦ ∏ i : Fin n, (x.1 i + (1 + u.1 i))) ∈ stumpDict S := by
  have hprod : ∀ s : Finset (Fin n),
      (fun x : S ↦ ∏ i ∈ s, (x.1 i + (1 + u.1 i))) ∈ stumpDict S := by
    intro s
    induction s using Finset.induction with
    | empty =>
        change (fun _ : S ↦ (1 : ZMod 2)) ∈ stumpDict S
        exact one_mem_stumpDict S
    | @insert i s his ih =>
        have hfact : (fun x : S ↦ ∏ j ∈ insert i s, (x.1 j + (1 + u.1 j))) =
            (fun x : S ↦ x.1 i + (1 + u.1 i)) *
              (fun x : S ↦ ∏ j ∈ s, (x.1 j + (1 + u.1 j))) := by
          ext x; simp [Finset.prod_insert his]
        rw [hfact]
        exact mul_mem_stumpDict_of_pairXor_and hxor hand (Or.inr ⟨i, 1 + u.1 i, rfl⟩) ih
  exact hprod Finset.univ

private lemma singleton_indicator_apply {n : ℕ} {S : Set (Fin n → ZMod 2)} (u x : S) :
    (∏ i : Fin n, (x.1 i + (1 + u.1 i))) = if x = u then 1 else 0 := by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  by_cases hxu : x = u
  · subst hxu
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases hz2 (x.1 i) with h | h <;> (rw [h]; decide)
  · simp only [hxu, ↓reduceIte]
    have hne : ∃ i : Fin n, x.1 i ≠ u.1 i := by
      by_contra hall
      push Not at hall
      exact hxu (Subtype.ext (funext hall))
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hz2 (x.1 i) with hx | hx <;> rcases hz2 (u.1 i) with hu | hu
    · exact absurd (hx.trans hu.symm) hi
    · rw [hx, hu]; decide
    · rw [hx, hu]; decide
    · exact absurd (hx.trans hu.symm) hi

private noncomputable def affineDualEvalMap {n : ℕ} (S : Set (Fin n → ZMod 2))
    (x₀ : Fin n → ZMod 2) :
    Module.Dual (ZMod 2) (spanSubspace S x₀) × ZMod 2 →ₗ[ZMod 2] (S → ZMod 2) where
  toFun := fun ⟨φ, c⟩ x ↦ φ ⟨x.1 + x₀, add_mem_spanSubspace x.2⟩ + c
  map_add' := fun ⟨φ₁, c₁⟩ ⟨φ₂, c₂⟩ ↦ by ext x; simp; ring
  map_smul' := fun r ⟨φ, c⟩ ↦ by ext x; simp; ring

private lemma affineDualEvalMap_injective {n : ℕ} {S : Set (Fin n → ZMod 2)}
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ S) :
    Function.Injective (affineDualEvalMap S x₀) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨φ, c⟩ h0
  have hc0 : c = 0 := by
    have h0x : x₀ + x₀ = 0 := funext fun i ↦ zmod2_add_self (x₀ i)
    have h0' : affineDualEvalMap S x₀ (φ, c) ⟨x₀, hx₀⟩ = 0 :=
      congrArg (fun f : S → ZMod 2 ↦ f ⟨x₀, hx₀⟩) h0
    simp only [affineDualEvalMap, LinearMap.coe_mk, AddHom.coe_mk] at h0'
    have hzero : (⟨x₀ + x₀, add_mem_spanSubspace hx₀⟩ : spanSubspace S x₀) = 0 :=
      Subtype.ext h0x
    rw [hzero, map_zero, zero_add] at h0'
    exact h0'
  subst hc0
  have hmem : ∀ v (hv : v ∈ spanSubspace S x₀), φ ⟨v, hv⟩ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
        rcases hu with ⟨x, hx, rfl⟩
        have h0' : affineDualEvalMap S x₀ (φ, 0) ⟨x, hx⟩ = 0 :=
          congrArg (fun f : S → ZMod 2 ↦ f ⟨x, hx⟩) h0
        simpa [affineDualEvalMap] using h0'
    | zero => exact φ.map_zero
    | add u w hu hw ihu ihw =>
        change u ∈ spanSubspace S x₀ at hu
        change w ∈ spanSubspace S x₀ at hw
        have h1 : (⟨u + w, Submodule.add_mem _ hu hw⟩ : spanSubspace S x₀) =
            ⟨u, hu⟩ + ⟨w, hw⟩ := rfl
        rw [h1, map_add, ihu, ihw, add_zero]
    | smul r u hu ihu =>
        change u ∈ spanSubspace S x₀ at hu
        have h1 : (⟨r • u, Submodule.smul_mem _ r hu⟩ : spanSubspace S x₀) =
            r • ⟨u, hu⟩ := rfl
        rw [h1, map_smul, ihu, smul_zero]
  exact Prod.ext (by ext ⟨v, hv⟩; exact hmem v hv) rfl

/-- **Four-way characterization of universal binary decision-stump dictionaries**:
for nonempty $S \subseteq \mathbb{F}_2^n$, the following are equivalent:
1. Every binary gate $x \mapsto g(x_i, x_j)$ on $S$ belongs to $\mathcal{D}(S)$.
2. Every pairwise XOR $x_i + x_j$ and pairwise AND $x_i x_j$ on $S$ belong to $\mathcal{D}(S)$.
3. $\mathcal{D}(S) = (S \to \mathbb{F}_2)$.
4. Every pairwise XOR on $S$ belongs to $\mathcal{D}(S)$ and $S$ is affinely independent over
   $\mathbb{F}_2$. -/
theorem stumpDict_universal_tfae {n : ℕ} {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) :
    List.TFAE [
      ∀ (i j : Fin n) (g : ZMod 2 → ZMod 2 → ZMod 2), (fun x : S ↦ g (x.1 i) (x.1 j)) ∈ stumpDict S,
      (∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) ∧
        (∀ i j : Fin n, (fun x : S ↦ x.1 i * x.1 j) ∈ stumpDict S),
      stumpDict S = Set.univ,
      (∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) ∧
        AffineIndependent (ZMod 2) (Subtype.val : S → Fin n → ZMod 2)
    ] := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype S := Fintype.ofFinite S
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hS with ⟨x₀, hx₀⟩
  tfae_have 1 → 2 := fun h ↦
    ⟨fun i j ↦ h i j (· + ·), fun i j ↦ h i j (· * ·)⟩
  tfae_have 2 → 3 := by
    rintro ⟨hxor, hand⟩
    ext f
    simp only [Set.mem_univ, iff_true]
    have hf_sum : f = ∑ u : S, (if f u = 1 then (fun x : S ↦ ∏ i : Fin n, (x.1 i + (1 + u.1 i)))
        else 0) := by
      ext x
      rw [Finset.sum_apply]
      simp_rw [apply_ite (fun h : S → ZMod 2 ↦ h x), Pi.zero_apply, singleton_indicator_apply]
      rw [Finset.sum_eq_single x]
      · rcases hz2 (f x) with hfx | hfx <;> simp [hfx]
      · intro u _ hux
        have hxu : x ≠ u := hux.symm
        simp [hxu]
      · intro hxmem
        exact False.elim (hxmem (Finset.mem_univ x))
    rw [hf_sum]
    refine Finset.sum_induction _ (fun h ↦ h ∈ stumpDict S)
      (fun _ _ ha hb ↦ add_mem_stumpDict_of_pairXor hxor ha hb) (zero_mem_stumpDict S) ?_
    intro u _
    split_ifs
    · exact singleton_indicator_mem_stumpDict hxor hand u
    · exact zero_mem_stumpDict S
  tfae_have 3 → 1 := fun huniv i j g ↦ huniv ▸ Set.mem_univ _
  tfae_have 3 ↔ 4 := by
    have h4_iff : ((∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) ∧
        AffineIndependent (ZMod 2) (Subtype.val : S → Fin n → ZMod 2)) ↔
        ((∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) ∧
          Module.finrank (ZMod 2) (spanSubspace S x₀) + 1 = Fintype.card S) := by
      refine and_congr_right fun _ ↦ ?_
      rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2)
        (Subtype.val : S → Fin n → ZMod 2) ⟨x₀, hx₀⟩]
      let p : {y : S // y ≠ ⟨x₀, hx₀⟩} → Fin n → ZMod 2 := fun y ↦ y.1.1 -ᵥ x₀
      have hspan_p : Submodule.span (ZMod 2) (Set.range p) = spanSubspace S x₀ := by
        apply le_antisymm
        · refine Submodule.span_le.2 ?_
          rintro v ⟨⟨⟨x, hx⟩, _⟩, rfl⟩
          change x - x₀ ∈ spanSubspace S x₀
          have hneg : -x₀ = x₀ := funext fun i ↦ zmod2_neg_eq_self (x₀ i)
          rw [sub_eq_add_neg, hneg]
          exact add_mem_spanSubspace hx
        · refine Submodule.span_le.2 ?_
          rintro v ⟨x, hx, rfl⟩
          by_cases hxx₀ : x = x₀
          · subst hxx₀
            have h0 : x + x = 0 := funext fun i ↦ zmod2_add_self (x i)
            rw [h0]
            exact Submodule.zero_mem _
          · refine Submodule.subset_span ⟨⟨⟨x, hx⟩, fun h ↦ hxx₀ (congrArg Subtype.val h)⟩, ?_⟩
            have hneg : -x₀ = x₀ := funext fun i ↦ zmod2_neg_eq_self (x₀ i)
            change x -ᵥ x₀ = x + x₀
            rw [vsub_eq_sub, sub_eq_add_neg, hneg]
      have hcard_sub : Fintype.card {y : S // y ≠ ⟨x₀, hx₀⟩} + 1 = Fintype.card S := by
        rw [Fintype.card_subtype_compl]
        simp only [Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨⟨x₀, hx₀⟩⟩
        omega
      rw [← hcard_sub, Nat.add_right_cancel_iff]
      refine ⟨fun hli ↦ ?_, fun hrank ↦ ?_⟩
      · rw [← hspan_p]
        exact (linearIndependent_iff_card_eq_finrank_span.1 hli).symm
      · exact linearIndependent_iff_card_eq_finrank_span.2 (by
          change Fintype.card {y : S // y ≠ ⟨x₀, hx₀⟩} =
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range p))
          rw [hspan_p, hrank])
    rw [h4_iff]
    let V := spanSubspace S x₀
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Finite (Module.Dual (ZMod 2) V) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
    have hΦ_inj : Function.Injective (affineDualEvalMap S x₀) :=
      affineDualEvalMap_injective hx₀
    refine ⟨fun huniv ↦ ?_, ?_⟩
    · have hxor : ∀ i j : Fin n, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S :=
        fun i j ↦ huniv ▸ Set.mem_univ _
      refine ⟨hxor, ?_⟩
      have hΦ_surj : Function.Surjective (affineDualEvalMap S x₀) := by
        intro f
        have hf : f ∈ stumpDict S := huniv ▸ Set.mem_univ f
        rcases hf with ⟨c, rfl⟩ | ⟨i, c, rfl⟩
        · exact ⟨⟨0, c⟩, by ext x; simp [affineDualEvalMap]⟩
        · refine ⟨⟨coordDual V i, c + x₀ i⟩, ?_⟩
          ext x
          simp only [affineDualEvalMap, LinearMap.coe_mk, AddHom.coe_mk, coordDual_apply,
            Pi.add_apply]
          calc x.1 i + x₀ i + (c + x₀ i) = x.1 i + c + (x₀ i + x₀ i) := by ring
            _ = x.1 i + c := by rw [zmod2_add_self, add_zero]
      have hcard_eq := Fintype.card_of_bijective ⟨hΦ_inj, hΦ_surj⟩
      rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
        Subspace.dual_finrank_eq, Fintype.card_fun, ZMod.card, ← pow_succ] at hcard_eq
      exact Nat.pow_right_injective (by norm_num) hcard_eq
    · rintro ⟨hxor, hrank⟩
      have hcard_eq : Fintype.card (Module.Dual (ZMod 2) V × ZMod 2) =
          Fintype.card (S → ZMod 2) := by
        rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
          Subspace.dual_finrank_eq, Fintype.card_fun, ZMod.card, ← pow_succ, hrank]
      have hΦ_surj : Function.Surjective (affineDualEvalMap S x₀) :=
        (Fintype.bijective_iff_injective_and_card (affineDualEvalMap S x₀)).2
          ⟨hΦ_inj, hcard_eq⟩ |>.2
      ext f
      simp only [Set.mem_univ, iff_true]
      obtain ⟨⟨φ, c⟩, rfl⟩ := hΦ_surj f
      rcases (pairXor_mem_stumpDict_iff_exhaust_dual hx₀).1 hxor φ with rfl | ⟨i, rfl⟩
      · exact Or.inl ⟨c, by ext x; simp [affineDualEvalMap]⟩
      · refine Or.inr ⟨i, x₀ i + c, ?_⟩
        ext x
        simp only [affineDualEvalMap, LinearMap.coe_mk, AddHom.coe_mk, coordDual_apply,
          Pi.add_apply]
        exact add_assoc (x.1 i) (x₀ i) c
  tfae_finish

/-- **Binary decision-stump VC / shattering capacity bound** (Yildiz 2015):
for any $S \subseteq \mathbb{F}_2^n$, if $\mathcal{D}(S) = (S \to \mathbb{F}_2)$, then
$|S| \le 1 + \lfloor \log_2(n + 1) \rfloor$. -/
theorem ncard_le_one_add_log_of_stumpDict_eq_univ {n : ℕ} (S : Set (Fin n → ZMod 2))
    (huniv : stumpDict S = Set.univ) :
    S.ncard ≤ 1 + Nat.log 2 (n + 1) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hS : S.Nonempty
  · rcases hS with ⟨x₀, hx₀⟩
    have h4 := ((stumpDict_universal_tfae ⟨x₀, hx₀⟩).out 3 4).1 huniv
    have hdim := finrank_le_log_of_pairXor_mem_stumpDict hx₀ h4.1
    let _ : Fintype S := Fintype.ofFinite S
    have hli := (affineIndependent_iff_linearIndependent_vsub (ZMod 2)
      (Subtype.val : S → Fin n → ZMod 2) ⟨x₀, hx₀⟩).1 h4.2
    let p : {y : S // y ≠ ⟨x₀, hx₀⟩} → Fin n → ZMod 2 := fun y ↦ y.1.1 -ᵥ x₀
    have hspan_le : Submodule.span (ZMod 2) (Set.range p) ≤ spanSubspace S x₀ := by
      refine Submodule.span_le.2 ?_
      rintro v ⟨⟨⟨x, hx⟩, _⟩, rfl⟩
      change x - x₀ ∈ spanSubspace S x₀
      have hneg : -x₀ = x₀ := funext fun i ↦ zmod2_neg_eq_self (x₀ i)
      rw [sub_eq_add_neg, hneg]
      exact add_mem_spanSubspace hx
    have hcard_eq : Fintype.card {y : S // y ≠ ⟨x₀, hx₀⟩} =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range p)) :=
      linearIndependent_iff_card_eq_finrank_span.1 hli
    have hrank_le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range p)) ≤
        Module.finrank (ZMod 2) (spanSubspace S x₀) :=
      Submodule.finrank_mono hspan_le
    have hcard_S : S.ncard = Fintype.card {y : S // y ≠ ⟨x₀, hx₀⟩} + 1 := by
      have hS_eq : Fintype.card S = S.ncard := by
        rw [Set.ncard_def, ← Set.coe_fintypeCard S]
        rfl
      rw [← hS_eq, Fintype.card_subtype_compl]
      simp only [Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨⟨x₀, hx₀⟩⟩
      omega
    omega
  · rw [Set.not_nonempty_iff_eq_empty.1 hS, Set.ncard_empty]
    omega

end AlgebraicStructure

section Witnesses

/-- Positive witness for `PaperLib.QueryComplexity.stumpDict`: on `Fin 3 → ZMod 2`, the 3-element
affinely independent XOR-feasible subset `{(0,0,0), (1,0,1), (0,1,1)}` satisfies
`stumpDict S = Set.univ`. -/
theorem exists_fin_three_stumpDict_univ :
    ∃ S : Set (Fin 3 → ZMod 2), S.Nonempty ∧ S.ncard = 3 ∧ stumpDict S = Set.univ := by
  let x₀ : Fin 3 → ZMod 2 := ![0, 0, 0]
  let x₁ : Fin 3 → ZMod 2 := ![1, 0, 1]
  let x₂ : Fin 3 → ZMod 2 := ![0, 1, 1]
  let S : Set (Fin 3 → ZMod 2) := {x₀, x₁, x₂}
  have h01 : x₀ ≠ x₁ := by decide
  have h02 : x₀ ≠ x₂ := by decide
  have h12 : x₁ ≠ x₂ := by decide
  have hcard : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02]), Set.ncard_pair h12]
  have hx₀ : x₀ ∈ S := by simp [S]
  refine ⟨S, ⟨x₀, hx₀⟩, hcard, ?_⟩
  ext f
  simp only [Set.mem_univ, iff_true]
  have hxor : ∀ i j : Fin 3, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inl ⟨0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨2, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨2, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inl ⟨0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inl ⟨0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
  have hand : ∀ i j : Fin 3, (fun x : S ↦ x.1 i * x.1 j) ∈ stumpDict S := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inl ⟨0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inl ⟨0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
    · exact Or.inr ⟨2, 0, by ext ⟨x, hx⟩; rcases hx with rfl | rfl | rfl <;> decide⟩
  have huniv : stumpDict S = Set.univ :=
    ((stumpDict_universal_tfae ⟨x₀, hx₀⟩).out 2 3).1 (And.intro hxor hand)
  exact huniv ▸ Set.mem_univ f

/-- Negative separation witness for `PaperLib.QueryComplexity.stumpDict`: on `Fin 3 → ZMod 2`,
the 4-element affine hull `{(0,0,0), (1,0,1), (0,1,1), (1,1,0)}` supports every pairwise XOR in
`stumpDict S` (attaining $2^2 = 4 \le 3 + 1$), yet does NOT realize all functions on `S`
because $4 > 1 + \lfloor \log_2(3 + 1) \rfloor = 3$ and $S$ is not affinely independent. -/
theorem exists_fin_three_xor_feasible_not_stumpDict_univ :
    ∃ S : Set (Fin 3 → ZMod 2), S.Nonempty ∧ S.ncard = 4 ∧
      (∀ i j : Fin 3, (fun x : S ↦ x.1 i + x.1 j) ∈ stumpDict S) ∧
      stumpDict S ≠ Set.univ := by
  let S : Set (Fin 3 → ZMod 2) := {x | x 0 + x 1 + x 2 = 0}
  have hx₀ : (0 : Fin 3 → ZMod 2) ∈ S := by simp [S]
  have heq : S = ((Finset.univ.filter (fun x : Fin 3 → ZMod 2 ↦ x 0 + x 1 + x 2 = 0) :
      Finset (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)) := by
    ext x; simp [S]
  have hcard : S.ncard = 4 := by
    rw [heq, Set.ncard_coe_finset]
    decide
  refine ⟨S, ⟨0, hx₀⟩, hcard, ?_, fun huniv ↦ ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inl ⟨0, by ext ⟨x, _⟩; exact zmod2_add_self (x 0)⟩
    · exact Or.inr ⟨2, 0, by ext ⟨x, hx⟩; simp [S] at hx ⊢; grind⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; simp [S] at hx ⊢; grind⟩
    · exact Or.inr ⟨2, 0, by ext ⟨x, hx⟩; simp [S] at hx ⊢; grind⟩
    · exact Or.inl ⟨0, by ext ⟨x, _⟩; exact zmod2_add_self (x 1)⟩
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; simp [S] at hx ⊢; grind⟩
    · exact Or.inr ⟨1, 0, by ext ⟨x, hx⟩; simp [S] at hx ⊢; grind⟩
    · exact Or.inr ⟨0, 0, by ext ⟨x, hx⟩; simp [S] at hx ⊢; grind⟩
    · exact Or.inl ⟨0, by ext ⟨x, _⟩; exact zmod2_add_self (x 2)⟩
  · have hbound := ncard_le_one_add_log_of_stumpDict_eq_univ S huniv
    rw [hcard, show Nat.log 2 (3 + 1) = 2 by decide] at hbound
    omega

end Witnesses

end PaperLib.QueryComplexity
