module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.Additive.SchoenBSG
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# Bounded-Torsion Freiman Structure and Approximate Homomorphism Extraction

Develops Ruzsa's bounded-exponent Freiman subgroup containment theorem, conversion of dense
additive triples into small-doubling subsets and bounded-index subgroups, and extraction of affine
and linear maps over $\mathbb{F}_p$ from partial graphs with dense additive triples:

1. **Ruzsa's bounded-exponent Freiman theorem**: in any additive commutative group $G$, if a
   nonempty finite subset $A \subseteq G$ satisfies $r \cdot a = 0$ for all $a \in A$ ($r \ge 1$)
   and $|A + A| \le K |A|$ ($K \ge 1$), then $\langle A \rangle$ is finite of cardinality at most
   $r^{\lfloor K^4 \rfloor} |A - A| \le K^2 r^{\lfloor K^4 \rfloor} |A|$.
2. **Dense additive triples to bounded subgroup span**: if $|\{(a, b) \in A \times A \mid a + b \in
   A\}| \ge c |A|^2$ ($0 < c \le 1$), Cauchy–Schwarz gives $E_+[A] \ge c^2 |A|^3$, and combining
   Schoen–Balog–Szemerédi–Gowers with Ruzsa's theorem yields $A' \subseteq A$ with $|A'| \ge
   \frac{c^2}{4} |A|$, $|A' + A'| \le (4096 c^{-8})^2 |A'|$, and bounded generated subgroup size.
3. **Affine and linear map extraction over $\mathbb{F}_p$**: for finite $V$ and arbitrary $W$ over
   $\mathbb{Z}/p\mathbb{Z}$, dense additive triples on the graph of $\phi : V \to W$ over
   $A \subseteq V$ yield an $\mathbb{F}_p$-linear map $D : V \toₗ[\mathrm{ZMod}\,p] W$ and shift
   $z \in W$ agreeing with $\phi$ on a positive fraction of $V$, and random-hyperplane averaging
   eliminates the shift $z$ with at most a $2 p$ loss when $V$ is nontrivial (giving unconditional
   dimension-independent homomorphism stability on all finite $\mathbb{F}_p$-vector spaces).

## Main results

* `PaperLib.Finset.finite_addSubgroupClosure_of_nsmul_eq_zero`,
  `PaperLib.Finset.natCard_addSubgroupClosure_le_mul_card_sub`,
  `PaperLib.Finset.card_addSubgroupClosure_le_of_nsmul_eq_zero`: Ruzsa's bounded-exponent Freiman
  theorem.
* `PaperLib.Finset.addEnergy_ge_of_card_additive_triples`,
  `PaperLib.Finset.exists_subset_card_add_le_of_additive_triples`,
  `PaperLib.Finset.exists_subset_card_addSubgroupClosure_le_of_additive_triples`: additive-triple
  energy bound and small-doubling / bounded-subgroup extraction.
* `PaperLib.QuadraticFourier.exists_affine_linearMap_of_additive_triples`,
  `PaperLib.QuadraticFourier.exists_linearMap_of_affine_agreement`,
  `PaperLib.QuadraticFourier.exists_linearMap_of_near_add`: affine and linear homomorphism
  extraction over `ZMod p`.

## References

* Imre Z. Ruzsa, *An analog of Freiman's theorem in groups*, Astérisque 258 (1999), 323–326,
  DOI `10.24033/ast.457`.
* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis 11 (2001),
  465–588, DOI `10.1007/s00039-001-0332-9`.
* Tomasz Schoen, *New bounds in Balog–Szemerédi–Gowers theorem*, Combinatorica 35 (2015), 695–701,
  DOI `10.1007/s00493-014-3077-4`.
* Alex Samorodnitsky, *Low-degree tests at large distances*, ACM Symposium on Theory of Computing
  (STOC 2007), 506–515, DOI `10.1145/1250790.1250864`.
* Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  DOI `10.1017/cbo9780511755149`.
-/

public section

open scoped BigOperators Pointwise Combinatorics.Additive Finset

namespace PaperLib.Finset

open _root_.Finset

section ClosureFiniteness

variable {G : Type*} [AddCommGroup G]

private lemma nsmul_eq_zero_of_mem_closure {A : Set G} {r : ℕ}
    (hrA : ∀ a ∈ A, r • a = 0) {w : G} (hw : w ∈ AddSubgroup.closure A) :
    r • w = 0 := by
  induction hw using AddSubgroup.closure_induction with
  | mem x hx => exact hrA x hx
  | zero => simp
  | add x y _ _ ihx ihy => rw [smul_add, ihx, ihy, add_zero]
  | neg x _ ihx => rw [smul_neg, ihx, neg_zero]

private lemma finite_and_natCard_closure_le_pow {X : Finset G} {r : ℕ} (hr : 1 ≤ r)
    (htors : ∀ x ∈ X, r • x = 0) :
    (AddSubgroup.closure (X : Set G) : Set G).Finite ∧
      Nat.card (AddSubgroup.closure (X : Set G)) ≤ r ^ #X := by
  classical
  have _ : NeZero r := ⟨by omega⟩
  let e : Fin #X ≃ X := X.equivFin.symm
  let evalMap : (Fin #X → ZMod r) → G := fun c ↦ ∑ i : Fin #X, (c i).val • (e i : G)
  have heval_mem : ∀ c : Fin #X → ZMod r, evalMap c ∈ AddSubgroup.closure (X : Set G) := by
    intro c
    refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (e i).2) _
  have hmod_smul : ∀ (n : ℕ) (i : Fin #X), n • (e i : G) = (n % r) • (e i : G) := by
    intro n i
    conv_lhs => rw [← Nat.div_add_mod n r]
    rw [add_smul, mul_comm r (n / r), mul_smul, htors (e i) (e i).2, smul_zero, zero_add]
  have hsurj : (AddSubgroup.closure (X : Set G) : Set G) ⊆ Set.range evalMap := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      let i₀ : Fin #X := e.symm ⟨x, hx⟩
      refine ⟨fun i ↦ if i = i₀ then (1 : ZMod r) else 0, ?_⟩
      dsimp [evalMap]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte]
        have hcast : ((1 : ℕ) : ZMod r).val = 1 % r := ZMod.val_natCast (n := r) 1
        have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
        rw [h1, hcast, ← hmod_smul 1 i₀, one_smul]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      · intro j _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    | zero =>
      exact ⟨0, by simp [evalMap]⟩
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      rcases ih₂ with ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩
      dsimp [evalMap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ZMod.val_add, ← hmod_smul ((c₁ i).val + (c₂ i).val) i, add_smul]
    | neg w₁ _ ih₁ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      refine ⟨-c₁, ?_⟩
      dsimp [evalMap]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum : ((-c₁ i).val + (c₁ i).val) • (e i : G) = 0 := by
        rw [hmod_smul, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, zero_smul]
      rw [add_smul] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
  have hrange_fin : (Set.range evalMap).Finite := Set.finite_range evalMap
  have hfin : (AddSubgroup.closure (X : Set G) : Set G).Finite := hrange_fin.subset hsurj
  have _ : Finite (AddSubgroup.closure (X : Set G)) := hfin.to_subtype
  let liftMap : (Fin #X → ZMod r) → AddSubgroup.closure (X : Set G) :=
    fun c ↦ ⟨evalMap c, heval_mem c⟩
  have hlift_surj : Function.Surjective liftMap := by
    rintro ⟨w, hw⟩
    rcases hsurj hw with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  have hcard : Nat.card (AddSubgroup.closure (X : Set G)) ≤ Nat.card (Fin #X → ZMod r) :=
    Nat.card_le_card_of_surjective liftMap hlift_surj
  have hdom : Nat.card (Fin #X → ZMod r) = r ^ #X := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact ⟨hfin, hcard.trans_eq hdom⟩

/-- If every element of a finite subset $A \subseteq G$ of an additive commutative group has
additive order dividing $r \ge 1$, then the subgroup $\langle A \rangle$ generated by $A$ is
finite. -/
theorem finite_addSubgroupClosure_of_nsmul_eq_zero {A : Finset G} {r : ℕ} (hr : 1 ≤ r)
    (htors : ∀ a ∈ A, r • a = 0) :
    (AddSubgroup.closure (A : Set G) : Set G).Finite :=
  (finite_and_natCard_closure_le_pow hr htors).1

end ClosureFiniteness

section RuzsaBoundedTorsion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma closure_subset_closure_add_sub {A X : Finset G} (hA : A.Nonempty)
    (hcov : (A - A) + A ⊆ X + (A - A)) :
    (AddSubgroup.closure (A : Set G) : Set G) ⊆
      (AddSubgroup.closure (X : Set G) : Set G) + ((A - A : Finset G) : Set G) := by
  set H : Set G := (AddSubgroup.closure (X : Set G) : Set G)
  set D : Set G := ((A - A : Finset G) : Set G)
  set S : Set G := H + D
  have h0D : (0 : G) ∈ D := by
    obtain ⟨a₀, ha₀⟩ := hA
    exact Finset.mem_coe.mpr (by simpa using Finset.sub_mem_sub ha₀ ha₀)
  have h0S : (0 : G) ∈ S := ⟨0, (AddSubgroup.closure (X : Set G)).zero_mem, 0, h0D, by simp⟩
  have hnegS : ∀ z ∈ S, -z ∈ S := by
    rintro _ ⟨u, hu, d, hd, rfl⟩
    rw [neg_add_rev]
    have hd' : -d ∈ D := by
      rcases Finset.mem_sub.mp (Finset.mem_coe.mp hd) with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      exact Finset.mem_coe.mpr (by simpa using Finset.sub_mem_sub ha₂ ha₁)
    exact ⟨-u, (AddSubgroup.closure (X : Set G)).neg_mem hu, -d, hd', add_comm _ _⟩
  have hstep_pos : ∀ z ∈ S, ∀ a ∈ A, z + a ∈ S := by
    rintro _ ⟨u, hu, d, hd, rfl⟩ a ha
    have hda : d + a ∈ ((X + (A - A) : Finset G) : Set G) := by
      have hmem : d + a ∈ (A - A) + A := Finset.add_mem_add (Finset.mem_coe.mp hd) ha
      exact Finset.mem_coe.mpr (hcov hmem)
    rcases Finset.mem_add.mp (Finset.mem_coe.mp hda) with ⟨x, hx, d', hd', hsum⟩
    refine ⟨u + x, (AddSubgroup.closure (X : Set G)).add_mem hu (AddSubgroup.subset_closure hx),
      d', Finset.mem_coe.mpr hd', ?_⟩
    dsimp
    rw [add_assoc, hsum, add_assoc]
  have hstep_neg : ∀ z ∈ S, ∀ a ∈ A, z - a ∈ S := by
    intro z hz a ha
    have h1 : (-z) + a ∈ S := hstep_pos (-z) (hnegS z hz) a ha
    simpa [sub_eq_add_neg, add_comm] using hnegS ((-z) + a) h1
  have hind : ∀ w ∈ AddSubgroup.closure (A : Set G),
      (∀ z ∈ S, z + w ∈ S) ∧ (∀ z ∈ S, z - w ∈ S) := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem a ha => exact ⟨fun z hz ↦ hstep_pos z hz a ha, fun z hz ↦ hstep_neg z hz a ha⟩
    | zero => exact ⟨fun z hz ↦ by simpa using hz, fun z hz ↦ by simpa using hz⟩
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [← add_assoc]; exact ih₂.1 _ (ih₁.1 z hz)
      · rw [sub_add_eq_sub_sub]; exact ih₂.2 _ (ih₁.2 z hz)
    | neg w₁ _ ih₁ =>
      refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [← sub_eq_add_neg]; exact ih₁.2 z hz
      · rw [sub_neg_eq_add]; exact ih₁.1 z hz
  intro w hw
  simpa using (hind w hw).1 0 h0S

/-- **Ruzsa's Bounded-Exponent Subgroup Containment Theorem** (`Nat.card` difference-set form): in
any additive commutative group $G$, if a nonempty finite subset $A \subseteq G$ satisfies
$r \cdot a = 0$ for all $a \in A$ ($r \ge 1$) and $\#(A + A) \le K \cdot \#A$ ($K \ge 1$), then
$\mathrm{Nat.card}(\langle A \rangle) \le r^{\lfloor K^4 \rfloor_+} \cdot \#(A - A)$. -/
theorem natCard_addSubgroupClosure_le_mul_card_sub {A : Finset G} (hA : A.Nonempty)
    {r : ℕ} (hr : 1 ≤ r) (htors : ∀ a ∈ A, r • a = 0) {K : ℝ} (hK : 1 ≤ K)
    (hadd : (#(A + A) : ℝ) ≤ K * #A) :
    Nat.card (AddSubgroup.closure (A : Set G)) ≤ r ^ ⌊K ^ 4⌋₊ * #(A - A) := by
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have : 0 ≤ K := by linarith
  have h31_eq : ((A - A) + A) + A = (3 : ℕ) • A - (1 : ℕ) • A := by
    have h3 : (3 : ℕ) • A = A + A + A := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
    rw [one_nsmul, h3, sub_eq_add_neg (A + A + A) A, sub_eq_add_neg A A,
      add_right_comm A (-A) A, add_right_comm (A + A) (-A) A]
  have hpr_nnrat : (#((3 : ℕ) • A - (1 : ℕ) • A) : ℚ≥0) ≤
      (#(A + A) / #A : ℚ≥0) ^ (3 + 1) * #A :=
    pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A 3 1
  have hpr_real : (#(((A - A) + A) + A) : ℝ) ≤ K ^ 4 * #A := by
    rw [h31_eq]
    have hcast : (#((3 : ℕ) • A - (1 : ℕ) • A) : ℝ) ≤
        ((#(A + A) : ℝ) / #A) ^ 4 * #A := by
      have h1 := (NNRat.cast_le (K := ℝ)).mpr hpr_nnrat
      simpa using h1
    have hdiv : (#(A + A) : ℝ) / #A ≤ K := (div_le_iff₀ hA_pos).mpr hadd
    calc (#((3 : ℕ) • A - (1 : ℕ) • A) : ℝ)
        ≤ ((#(A + A) : ℝ) / #A) ^ 4 * #A := hcast
      _ ≤ K ^ 4 * #A := by gcongr
  obtain ⟨X, hX_sub, hX_card, hcov⟩ := ruzsa_covering_add hA hpr_real
  have hX_floor : #X ≤ ⌊K ^ 4⌋₊ := Nat.le_floor hX_card
  have hX_tors : ∀ x ∈ X, r • x = 0 := by
    intro x hx
    refine nsmul_eq_zero_of_mem_closure (fun a ha ↦ htors a (Finset.mem_coe.mp ha)) ?_
    have hx' : x ∈ (A - A) + A := hX_sub hx
    rcases Finset.mem_add.mp hx' with ⟨d, hd, a₃, ha₃, rfl⟩
    rcases Finset.mem_sub.mp hd with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    exact AddSubgroup.add_mem _ (AddSubgroup.sub_mem _
      (AddSubgroup.subset_closure ha₁) (AddSubgroup.subset_closure ha₂))
      (AddSubgroup.subset_closure ha₃)
  obtain ⟨hX_fin, hX_natCard⟩ := finite_and_natCard_closure_le_pow hr hX_tors
  have hA_fin : (AddSubgroup.closure (A : Set G) : Set G).Finite :=
    finite_addSubgroupClosure_of_nsmul_eq_zero hr htors
  have _ : Finite (AddSubgroup.closure (X : Set G)) := hX_fin.to_subtype
  have _ : Finite (AddSubgroup.closure (A : Set G)) := hA_fin.to_subtype
  have hsub_incl : (AddSubgroup.closure (A : Set G) : Set G) ⊆
      (AddSubgroup.closure (X : Set G) : Set G) + ((A - A : Finset G) : Set G) :=
    closure_subset_closure_add_sub hA hcov
  classical
  have _ : Fintype (AddSubgroup.closure (X : Set G)) := Fintype.ofFinite _
  have _ : Fintype (AddSubgroup.closure (A : Set G)) := Fintype.ofFinite _
  let sumFinset : Finset G :=
    (Finset.univ : Finset (AddSubgroup.closure (X : Set G))).biUnion fun u ↦
      (A - A).image fun d ↦ (u : G) + d
  have hmem_sum : ∀ w : AddSubgroup.closure (A : Set G), (w : G) ∈ sumFinset := by
    intro w
    rcases hsub_incl w.2 with ⟨u, hu, d, hd, hsum⟩
    rw [Finset.mem_biUnion]
    refine ⟨⟨u, hu⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨d, Finset.mem_coe.mp hd, hsum⟩⟩
  have hcard_le : Fintype.card (AddSubgroup.closure (A : Set G)) ≤ #sumFinset := by
    let emb : AddSubgroup.closure (A : Set G) → sumFinset := fun w ↦ ⟨(w : G), hmem_sum w⟩
    have hinj : Function.Injective emb := by
      intro w₁ w₂ h
      exact Subtype.ext (Subtype.mk.inj h)
    simpa using Fintype.card_le_of_injective emb hinj
  have hbiUnion : #sumFinset ≤
      Fintype.card (AddSubgroup.closure (X : Set G)) * #(A - A) := by
    calc #sumFinset
        ≤ ∑ _u : AddSubgroup.closure (X : Set G), #(A - A) := by
          refine (Finset.card_biUnion_le).trans ?_
          exact Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
      _ = Fintype.card (AddSubgroup.closure (X : Set G)) * #(A - A) := by simp
  have hpow_mono : r ^ #X ≤ r ^ ⌊K ^ 4⌋₊ := Nat.pow_le_pow_right hr hX_floor
  rw [Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card] at hX_natCard
  exact hcard_le.trans (hbiUnion.trans (Nat.mul_le_mul_right _ (hX_natCard.trans hpow_mono)))

/-- **Ruzsa's Bounded-Exponent Subgroup Containment Theorem**: in any additive commutative group
$G$, if a nonempty finite subset $A \subseteq G$ satisfies $r \cdot a = 0$ for all $a \in A$
($r \ge 1$) and $\#(A + A) \le K \cdot \#A$ ($K \ge 1$), then
$(\mathrm{Nat.card}(\langle A \rangle) : \mathbb{R}) \le K^2 \cdot r^{\lfloor K^4 \rfloor_+}
\cdot \#A$. -/
theorem card_addSubgroupClosure_le_of_nsmul_eq_zero {A : Finset G} (hA : A.Nonempty)
    {r : ℕ} (hr : 1 ≤ r) (htors : ∀ a ∈ A, r • a = 0) {K : ℝ} (hK : 1 ≤ K)
    (hadd : (#(A + A) : ℝ) ≤ K * #A) :
    (Nat.card (AddSubgroup.closure (A : Set G)) : ℝ) ≤
      K ^ 2 * (r : ℝ) ^ ⌊K ^ 4⌋₊ * #A := by
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hnat := natCard_addSubgroupClosure_le_mul_card_sub hA hr htors hK hadd
  have hsub_real : (#(A - A) : ℝ) ≤ K ^ 2 * #A := by
    have htri : (#(A - A) : ℝ) * (#A : ℝ) ≤ (#(A + A) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast ruzsa_triangle_inequality_sub_add_add A A A
    have hsq : (#(A + A) : ℝ) ^ 2 ≤ (K * #A) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hadd 2
    refine le_of_mul_le_mul_right ?_ hA_pos
    calc (#(A - A) : ℝ) * #A
        ≤ (K * #A) ^ 2 := htri.trans hsq
      _ = (K ^ 2 * #A) * #A := by ring
  calc (Nat.card (AddSubgroup.closure (A : Set G)) : ℝ)
      ≤ ((r ^ ⌊K ^ 4⌋₊ * #(A - A) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (r : ℝ) ^ ⌊K ^ 4⌋₊ * (#(A - A) : ℝ) := by push_cast; ring
    _ ≤ (r : ℝ) ^ ⌊K ^ 4⌋₊ * (K ^ 2 * #A) := by gcongr
    _ = K ^ 2 * (r : ℝ) ^ ⌊K ^ 4⌋₊ * #A := by ring

/-- If at least $c \cdot (\#A)^2$ ordered pairs $(a, b) \in A \times A$ have sum $a + b \in A$
($c \ge 0$), then the additive energy of $A$ satisfies $c^2 \cdot (\#A)^3 \le E_+[A]$. -/
theorem addEnergy_ge_of_card_additive_triples {A : Finset G} {c : ℝ} (hc : 0 ≤ c)
    (htriples : c * (#A : ℝ) ^ 2 ≤ (#((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ A) : ℝ)) :
    c ^ 2 * (#A : ℝ) ^ 3 ≤ (E[A] : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hconv_sum : #((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ A) =
      ∑ s ∈ A, A.addConvolution A s := by
    simp only [Finset.addConvolution, Finset.sum_card_fiberwise_eq_card_filter]
  have hcs : (∑ s ∈ A, (A.addConvolution A s : ℝ)) ^ 2 ≤
      (#A : ℝ) * ∑ s ∈ A, (A.addConvolution A s : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := A) (f := fun s ↦ (A.addConvolution A s : ℝ))
  have hsub_sum : ∑ s ∈ A, (A.addConvolution A s : ℝ) ^ 2 ≤
      ∑ s ∈ A + A, (A.addConvolution A s : ℝ) ^ 2 := by
    have hinter : ∑ s ∈ A, (A.addConvolution A s : ℝ) ^ 2 =
        ∑ s ∈ A ∩ (A + A), (A.addConvolution A s : ℝ) ^ 2 := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro s hsA hsnot
      have hnotadd : s ∉ A + A := fun h ↦ hsnot (Finset.mem_inter.mpr ⟨hsA, h⟩)
      have hzero : A.addConvolution A s = 0 := by
        rw [Finset.addConvolution, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp heq
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact hnotadd (heq ▸ Finset.add_mem_add hp1 hp2)
      simp [hzero]
    rw [hinter]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _
  have hE_eq : (E[A] : ℝ) = ∑ s ∈ A + A, (A.addConvolution A s : ℝ) ^ 2 := by
    exact_mod_cast Finset.addEnergy_eq_sum_sq' A A
  have h1 : (c * (#A : ℝ) ^ 2) ^ 2 ≤ (#A : ℝ) * (E[A] : ℝ) := by
    have hsum_ge : c * (#A : ℝ) ^ 2 ≤ ∑ s ∈ A, (A.addConvolution A s : ℝ) := by
      rw [← Nat.cast_sum, ← hconv_sum]
      exact htriples
    calc (c * (#A : ℝ) ^ 2) ^ 2
        ≤ (∑ s ∈ A, (A.addConvolution A s : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_ge 2
      _ ≤ (#A : ℝ) * ∑ s ∈ A, (A.addConvolution A s : ℝ) ^ 2 := hcs
      _ ≤ (#A : ℝ) * (E[A] : ℝ) := by rw [hE_eq]; gcongr
  refine le_of_mul_le_mul_left ?_ hA_pos
  calc (#A : ℝ) * (c ^ 2 * (#A : ℝ) ^ 3)
      = (c * (#A : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (#A : ℝ) * (E[A] : ℝ) := h1

/-- **Dense Additive Triples to Small Doubling**: if a nonempty finite subset $A \subseteq G$ of an
additive commutative group satisfies $\#\{(a, b) \in A \times A \mid a + b \in A\} \ge c \cdot
(\#A)^2$ with $0 < c \le 1$, then there exists a nonempty subset $A' \subseteq A$ with
$\frac{c^2}{4} \#A \le \#A'$ and $\#(A' + A') \le (4096 \, c^{-8})^2 \#A'$. -/
theorem exists_subset_card_add_le_of_additive_triples {A : Finset G} (hA : A.Nonempty)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (htriples : c * (#A : ℝ) ^ 2 ≤ (#((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ A) : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ A'.Nonempty ∧
      c ^ 2 / 4 * #A ≤ #A' ∧
      (#(A' + A') : ℝ) ≤ (4096 / c ^ 8) ^ 2 * #A' := by
  have hE : (#A : ℝ) ^ 3 / (1 / c ^ 2) ≤ (E[A] : ℝ) := by
    rw [div_div_eq_mul_div, div_one, mul_comm]
    exact addEnergy_ge_of_card_additive_triples hc_pos.le htriples
  have hK1 : 1 ≤ 1 / c ^ 2 := by
    rw [one_le_div (by positivity)]
    nlinarith
  obtain ⟨A', hA'A, hA'_lb, hA'_add⟩ := schoen_balog_szemeredi_gowers_add hK1 hA hE
  have hA'_lb' : c ^ 2 / 4 * (#A : ℝ) ≤ (#A' : ℝ) := by
    calc c ^ 2 / 4 * (#A : ℝ)
        = (#A : ℝ) / (4 * (1 / c ^ 2)) := by field_simp
      _ ≤ (#A' : ℝ) := hA'_lb
  have hA'_pos : (0 : ℝ) < #A' := lt_of_lt_of_le (by
    have : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    positivity) hA'_lb'
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA'_pos)
  have hconst : (4096 * (1 / c ^ 2) ^ 4) ^ 2 = (4096 / c ^ 8) ^ 2 := by
    congr 1; field_simp
  rw [hconst] at hA'_add
  exact ⟨A', hA'A, hA'_ne, hA'_lb', hA'_add⟩

/-- **Dense Additive Triples to Bounded Subgroup Span**: under the hypotheses of
`PaperLib.Finset.exists_subset_card_add_le_of_additive_triples`, if additionally $r \cdot a = 0$
for all $a \in A$ ($r \ge 1$), then there exists a nonempty subset $A' \subseteq A$ with
$\frac{c^2}{4} \#A \le \#A'$ whose generated subgroup $\langle A' \rangle$ satisfies
$(\mathrm{Nat.card}(\langle A' \rangle) : \mathbb{R}) \le K^2 r^{\lfloor K^4 \rfloor_+} \#A'$ for
$K = (4096 \, c^{-8})^2$. -/
theorem exists_subset_card_addSubgroupClosure_le_of_additive_triples {A : Finset G}
    (hA : A.Nonempty) {r : ℕ} (hr : 1 ≤ r) (htors : ∀ a ∈ A, r • a = 0)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (htriples : c * (#A : ℝ) ^ 2 ≤ (#((A ×ˢ A).filter fun p ↦ p.1 + p.2 ∈ A) : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ A'.Nonempty ∧
      c ^ 2 / 4 * #A ≤ #A' ∧
      (Nat.card (AddSubgroup.closure (A' : Set G)) : ℝ) ≤
        ((4096 / c ^ 8) ^ 2) ^ 2 * (r : ℝ) ^ ⌊((4096 / c ^ 8) ^ 2) ^ 4⌋₊ * #A' := by
  obtain ⟨A', hA'A, hA'ne, hA'lb, hA'add⟩ :=
    exists_subset_card_add_le_of_additive_triples hA hc_pos hc_le htriples
  have hc8_le : c ^ 8 ≤ 1 := pow_le_one₀ hc_pos.le hc_le
  have hdiv_ge : 1 ≤ 4096 / c ^ 8 := by
    rw [one_le_div (by positivity)]
    linarith
  have hK_ge : 1 ≤ (4096 / c ^ 8) ^ 2 := by nlinarith
  have hA'tors : ∀ a ∈ A', r • a = 0 := fun a ha ↦ htors a (hA'A ha)
  have hsub := card_addSubgroupClosure_le_of_nsmul_eq_zero hA'ne hr hA'tors hK_ge hA'add
  exact ⟨A', hA'A, hA'ne, hA'lb, hsub⟩

end RuzsaBoundedTorsion

end PaperLib.Finset

namespace PaperLib.QuadraticFourier

open _root_.Finset

section VectorSpaceExtraction

private lemma card_dotProduct_eq_one {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ZMod p} (hu : u ≠ 0) :
    p * #(Finset.univ.filter fun c : ι → ZMod p ↦ dotProduct c u = 1) =
      Fintype.card (ι → ZMod p) := by
  have hp_ne : ∃ i₀ : ι, u i₀ ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨i₀, hi₀⟩ := hp_ne
  let e : ι → ZMod p := Pi.single i₀ (u i₀)⁻¹
  have he_dot : dotProduct e u = 1 := by
    dsimp [e]; rw [single_dotProduct, inv_mul_cancel₀ hi₀]
  let fiber (a : ZMod p) : Finset (ι → ZMod p) :=
    Finset.univ.filter fun c ↦ dotProduct c u = a
  have hpart : ∑ a : ZMod p, #(fiber a) = Fintype.card (ι → ZMod p) := by
    simpa [fiber] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (ι → ZMod p)))
        (t := (Finset.univ : Finset (ZMod p))) (g := fun c ↦ dotProduct c u))
  have hcard_eq : ∀ a : ZMod p, #(fiber a) = #(fiber 1) := by
    intro a
    refine Finset.card_bij (fun c _ ↦ c + (1 - a) • e) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [add_dotProduct, smul_dotProduct, hc.2, he_dot, smul_eq_mul, mul_one, add_sub_cancel]
    · intro c₁ _ c₂ _ h
      exact add_right_cancel h
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨c - (1 - a) • e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel _ _⟩
      rw [sub_dotProduct, smul_dotProduct, hc.2, he_dot, smul_eq_mul, mul_one]
      ring
  calc p * #(fiber 1)
      = ∑ _a : ZMod p, #(fiber 1) := by simp [ZMod.card]
    _ = ∑ a : ZMod p, #(fiber a) := Finset.sum_congr rfl fun a _ ↦ (hcard_eq a).symm
    _ = Fintype.card (ι → ZMod p) := hpart

private lemma exists_linear_section_submodule_prod {p : ℕ} [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W]
    (H : Submodule (ZMod p) (V × W)) [Finite H] :
    let U : Submodule (ZMod p) V := H.map (LinearMap.fst (ZMod p) V W)
    let H₀ : Submodule (ZMod p) W := H.comap (LinearMap.inr (ZMod p) V W)
    ∃ D : V →ₗ[ZMod p] W,
      (∀ u : U, ((u : V), D (u : V)) ∈ H) ∧
      Finite U ∧ Finite H₀ ∧
      Nat.card H = Nat.card U * Nat.card H₀ := by
  classical
  intro U H₀
  let bU := Module.Basis.ofVectorSpace (ZMod p) U
  have hbU_mem : ∀ i, ∃ y : W, ((bU i : V), y) ∈ H := by
    intro i
    rcases (bU i).2 with ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨y, hxy⟩
  let L₀ : U →ₗ[ZMod p] W := bU.constr (ZMod p) fun i ↦ Classical.choose (hbU_mem i)
  have hL₀_mem : ∀ u : U, ((u : V), L₀ u) ∈ H := by
    let secMap : U →ₗ[ZMod p] V × W := LinearMap.prod U.subtype L₀
    have hbasis : ∀ v ∈ Set.range bU, secMap v ∈ H := by
      rintro _ ⟨i, rfl⟩
      have h1 : L₀ (bU i) = Classical.choose (hbU_mem i) :=
        bU.constr_basis (ZMod p) (fun j ↦ Classical.choose (hbU_mem j)) i
      change ((bU i : V), L₀ (bU i)) ∈ H
      rw [h1]
      exact Classical.choose_spec (hbU_mem i)
    intro u
    have hu : u ∈ Submodule.span (ZMod p) (Set.range bU) := by
      rw [bU.span_eq]; trivial
    change secMap u ∈ H
    induction hu using Submodule.span_induction with
    | mem x hx => exact hbasis x hx
    | zero => rw [map_zero]; exact H.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact H.add_mem ihx ihy
    | smul a x _ ihx => rw [map_smul]; exact H.smul_mem a ihx
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let projU : V →ₗ[ZMod p] U :=
    (LinearMap.fst (ZMod p) U Q).comp (U.prodEquivOfIsCompl Q hQ).symm.toLinearMap
  have hprojU_id : ∀ u : U, projU (u : V) = u := by
    intro u
    have hpair : (U.prodEquivOfIsCompl Q hQ) (u, 0) = (u : V) := by simp
    dsimp [projU]
    rw [← hpair, LinearEquiv.symm_apply_apply]
  let D : V →ₗ[ZMod p] W := L₀.comp projU
  have hD_mem : ∀ u : U, ((u : V), D (u : V)) ∈ H := by
    intro u; dsimp [D]; rw [hprojU_id u]; exact hL₀_mem u
  let decompEquiv : H ≃ (U × H₀) :=
    { toFun := fun h ↦
        let u : U := ⟨h.1.1, ⟨h.1, h.2, rfl⟩⟩
        (u, ⟨h.1.2 - D h.1.1, by
          have h1 : (h.1.1, D h.1.1) ∈ H := hD_mem u
          have hsub : h.1 - (h.1.1, D h.1.1) ∈ H := H.sub_mem h.2 h1
          have hzero : h.1 - (h.1.1, D h.1.1) = (0, h.1.2 - D h.1.1) := by ext <;> simp
          rw [hzero] at hsub
          exact hsub⟩)
      invFun := fun uz ↦
        ⟨((uz.1 : V), D (uz.1 : V) + (uz.2 : W)), by
          have h1 : ((uz.1 : V), D (uz.1 : V)) ∈ H := hD_mem uz.1
          have h2 : ((0 : V), (uz.2 : W)) ∈ H := uz.2.2
          simpa using H.add_mem h1 h2⟩
      left_inv := fun h ↦ by ext <;> simp
      right_inv := fun ⟨u, z⟩ ↦ by ext <;> simp }
  have _ : Finite (U × H₀) := Finite.of_equiv H decompEquiv
  have _ : Nonempty H₀ := ⟨0⟩
  have _ : Nonempty U := ⟨0⟩
  have hfinU : Finite U := Finite.prod_left H₀
  have hfinH₀ : Finite H₀ := Finite.prod_right U
  refine ⟨D, hD_mem, hfinU, hfinH₀, ?_⟩
  rw [Nat.card_congr decompEquiv, Nat.card_prod]

private lemma exists_affine_linearMap_of_bounded_closure {p : ℕ} [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module (ZMod p) W] [DecidableEq W]
    (A : Finset V) (φ : V → W) {β : ℝ} (hβ_pos : 0 < β) (hp_one : 1 ≤ p)
    (hA_ge : β * (Fintype.card V : ℝ) ≤ #A)
    {Γ Γ' : Finset (V × W)} (hΓ_def : Γ = A.image fun x ↦ (x, φ x))
    (hΓ_tors : ∀ w ∈ Γ, p • w = 0)
    (hΓ'Γ : Γ' ⊆ Γ) (hΓ'ne : Γ'.Nonempty)
    (hΓ'lb : β ^ 2 / 4 * #Γ ≤ #Γ')
    (hΓ'sub : (Nat.card (AddSubgroup.closure (Γ' : Set (V × W))) : ℝ) ≤
      ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊ * #Γ') :
    ∃ (D : V →ₗ[ZMod p] W) (z : W),
      β ^ 3 / (4 * ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊) *
          (Fintype.card V : ℝ) ≤
        (#(A.filter fun x ↦ φ x = D x + z) : ℝ) := by
  classical
  set K : ℝ := (4096 / β ^ 8) ^ 2
  let H : Submodule (ZMod p) (V × W) := Submodule.span (ZMod p) (Γ' : Set (V × W))
  have hH_carrier : (H : Set (V × W)) =
      (AddSubgroup.closure (Γ' : Set (V × W)) : Set (V × W)) := by
    apply Set.Subset.antisymm
    · intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx => exact AddSubgroup.subset_closure hx
      | zero => exact (AddSubgroup.closure _).zero_mem
      | add x y _ _ ihx ihy => exact (AddSubgroup.closure _).add_mem ihx ihy
      | smul a x _ ihx =>
        have ha : a • x = a.val • x := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        rw [ha]
        exact AddSubgroup.nsmul_mem _ ihx a.val
    · intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact H.zero_mem
      | add x y _ _ ihx ihy => exact H.add_mem ihx ihy
      | neg x _ ihx => exact H.neg_mem ihx
  have hH_fin : (H : Set (V × W)).Finite := by
    rw [hH_carrier]
    exact PaperLib.Finset.finite_addSubgroupClosure_of_nsmul_eq_zero hp_one fun w hw ↦
      hΓ_tors w (hΓ'Γ hw)
  have _ : Finite H := hH_fin.to_subtype
  have hH_natCard : Nat.card H = Nat.card (AddSubgroup.closure (Γ' : Set (V × W))) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hH_carrier x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hH_carrier x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let U : Submodule (ZMod p) V := H.map (LinearMap.fst (ZMod p) V W)
  let H₀ : Submodule (ZMod p) W := H.comap (LinearMap.inr (ZMod p) V W)
  obtain ⟨D, hD_mem, hfinU, hfinH₀, hcard_prod'⟩ := exists_linear_section_submodule_prod H
  have _ : Finite U := hfinU
  have _ : Finite H₀ := hfinH₀
  have _ : Fintype U := Fintype.ofFinite U
  have _ : Fintype H₀ := Fintype.ofFinite H₀
  have hcard_prod : Nat.card H = Fintype.card U * Fintype.card H₀ := by
    change Nat.card H = Nat.card U * Nat.card H₀ at hcard_prod'
    rwa [Nat.card_eq_fintype_card (α := U), Nat.card_eq_fintype_card (α := H₀)] at hcard_prod'
  have hΓ'_le_U : #Γ' ≤ Fintype.card U := by
    let fstU : Γ' → U := fun q ↦ ⟨q.1.1, ⟨q.1, Submodule.subset_span q.2, rfl⟩⟩
    have hinj : Function.Injective fstU := by
      intro q₁ q₂ h
      have hx : q₁.1.1 = q₂.1.1 := congrArg Subtype.val h
      rcases Finset.mem_image.mp (hΓ_def ▸ hΓ'Γ q₁.2) with ⟨x₁, _, hx₁⟩
      rcases Finset.mem_image.mp (hΓ_def ▸ hΓ'Γ q₂.2) with ⟨x₂, _, hx₂⟩
      apply Subtype.ext
      rw [← hx₁, ← hx₂] at hx ⊢
      dsimp at hx
      rw [hx]
    simpa using Fintype.card_le_of_injective fstU hinj
  have hΓ'_pos_nat : 0 < #Γ' := hΓ'ne.card_pos
  have hΓ'_pos : (0 : ℝ) < #Γ' := Nat.cast_pos.mpr hΓ'_pos_nat
  have hH₀_card_le : (Fintype.card H₀ : ℝ) ≤ K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊ := by
    refine le_of_mul_le_mul_left ?_ hΓ'_pos
    calc (#Γ' : ℝ) * Fintype.card H₀
        ≤ (Fintype.card U : ℝ) * Fintype.card H₀ := by gcongr
      _ = (Nat.card H : ℝ) := by exact_mod_cast hcard_prod.symm
      _ = (Nat.card (AddSubgroup.closure (Γ' : Set (V × W))) : ℝ) := by rw [hH_natCard]
      _ ≤ K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊ * #Γ' := hΓ'sub
      _ = (#Γ' : ℝ) * (K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊) := by ring
  let resMap : Γ' → H₀ := fun q ↦
    let u : U := ⟨q.1.1, ⟨q.1, Submodule.subset_span q.2, rfl⟩⟩
    ⟨q.1.2 - D q.1.1, by
      have hsub : q.1 - (q.1.1, D q.1.1) ∈ H := H.sub_mem (Submodule.subset_span q.2) (hD_mem u)
      have hzero : q.1 - (q.1.1, D q.1.1) = (0, q.1.2 - D q.1.1) := by ext <;> simp
      rw [hzero] at hsub
      exact hsub⟩
  have hsum_fibers :
      ∑ z : H₀, #(Finset.univ.filter fun q : Γ' ↦ resMap q = z) = #Γ' := by
    simpa using
      (Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset Γ'))
        (t := (Finset.univ : Finset H₀)) (g := resMap))
  have hex_z : ∃ z : H₀,
      (#Γ' : ℝ) ≤ (Fintype.card H₀ : ℝ) *
        (#(Finset.univ.filter fun q : Γ' ↦ resMap q = z) : ℝ) := by
    by_contra! hlt
    have hsum_lt : (∑ z : H₀, (#(Finset.univ.filter fun q : Γ' ↦ resMap q = z) : ℝ)) *
        (Fintype.card H₀ : ℝ) < (Fintype.card H₀ : ℝ) * (#Γ' : ℝ) := by
      rw [Finset.sum_mul]
      calc ∑ z : H₀, (#(Finset.univ.filter fun q : Γ' ↦ resMap q = z) : ℝ) * Fintype.card H₀
          < ∑ _z : H₀, (#Γ' : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ ?_
            linarith [hlt z]
        _ = (Fintype.card H₀ : ℝ) * (#Γ' : ℝ) := by simp
    have hsum_eq : (∑ z : H₀, (#(Finset.univ.filter fun q : Γ' ↦ resMap q = z) : ℝ)) = #Γ' := by
      exact_mod_cast hsum_fibers
    rw [hsum_eq, mul_comm] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨z₀, hz₀⟩ := hex_z
  refine ⟨D, (z₀ : W), ?_⟩
  have hfib_le_A :
      #(Finset.univ.filter fun q : Γ' ↦ resMap q = z₀) ≤
        #(A.filter fun x ↦ φ x = D x + (z₀ : W)) := by
    refine Finset.card_le_card_of_injOn (fun q ↦ q.1.1) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases Finset.mem_image.mp (hΓ_def ▸ hΓ'Γ q.2) with ⟨x, hxA, hxeq⟩
      have hx1 : q.1.1 = x := (congrArg Prod.fst hxeq).symm
      have hx2 : q.1.2 = φ x := (congrArg Prod.snd hxeq).symm
      have hres : q.1.2 - D q.1.1 = (z₀ : W) := congrArg Subtype.val hq
      rw [hx1, hx2] at hres
      dsimp
      rw [hx1]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxA, eq_add_of_sub_eq' hres⟩)
    · intro q₁ _ q₂ _ h
      dsimp at h
      rcases Finset.mem_image.mp (hΓ_def ▸ hΓ'Γ q₁.2) with ⟨x₁, _, hx₁⟩
      rcases Finset.mem_image.mp (hΓ_def ▸ hΓ'Γ q₂.2) with ⟨x₂, _, hx₂⟩
      have hx12 : x₁ = x₂ := by
        have h1 : q₁.1.1 = x₁ := (congrArg Prod.fst hx₁).symm
        have h2 : q₂.1.1 = x₂ := (congrArg Prod.fst hx₂).symm
        rwa [h1, h2] at h
      apply Subtype.ext
      rw [← hx₁, ← hx₂, hx12]
  have : 0 < K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊ := by
    have : 0 < 4096 / β ^ 8 := by positivity
    positivity
  have hH₀_pos : (0 : ℝ) < Fintype.card H₀ := Nat.cast_pos.mpr Fintype.card_pos
  have hΓ_card : #Γ = #A :=
    hΓ_def ▸ Finset.card_image_of_injective A fun _ _ h ↦ congrArg Prod.fst h
  have hΓ'_v_ge : β ^ 3 / 4 * (Fintype.card V : ℝ) ≤ #Γ' := by
    calc β ^ 3 / 4 * (Fintype.card V : ℝ)
        = β ^ 2 / 4 * (β * Fintype.card V) := by ring
      _ ≤ β ^ 2 / 4 * #A := by gcongr
      _ = β ^ 2 / 4 * #Γ := by rw [hΓ_card]
      _ ≤ #Γ' := hΓ'lb
  calc β ^ 3 / (4 * K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊) * (Fintype.card V : ℝ)
      = (β ^ 3 / 4 * (Fintype.card V : ℝ)) / (K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊) := by ring
    _ ≤ (#Γ' : ℝ) / (K ^ 2 * (p : ℝ) ^ ⌊K ^ 4⌋₊) := by gcongr
    _ ≤ (#Γ' : ℝ) / (Fintype.card H₀ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hH₀_pos hH₀_card_le
    _ ≤ (#(Finset.univ.filter fun q : Γ' ↦ resMap q = z₀) : ℝ) :=
        (div_le_iff₀ hH₀_pos).mpr (by linarith)
    _ ≤ (#(A.filter fun x ↦ φ x = D x + (z₀ : W)) : ℝ) := by exact_mod_cast hfib_le_A


/-- **Affine Linear Map Extraction over $\mathbb{F}_p$**: let $p$ be a prime, let $V$ be a finite
`ZMod p`-vector space, let $W$ be any `ZMod p`-vector space, and let $A \subseteq V$ and
$\phi : V \to W$ satisfy
$\#\{(x, y) \in A \times A \mid x + y \in A \wedge \phi(x) + \phi(y) = \phi(x + y)\} \ge \beta
|V|^2$ for some $0 < \beta \le 1$. Put $K = (4096 \, \beta^{-8})^2$. Then there exist a
`ZMod p`-linear map $D : V \toₗ[\mathrm{ZMod}\,p] W$ and a shift $z \in W$ such that
$\#\{x \in A \mid \phi(x) = D x + z\} \ge \frac{\beta^3}{4 K^2 p^{\lfloor K^4 \rfloor_+}} |V|$. -/
theorem exists_affine_linearMap_of_additive_triples {p : ℕ} [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module (ZMod p) W] [DecidableEq W]
    (A : Finset V) (φ : V → W) {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (htriples : β * (Fintype.card V : ℝ) ^ 2 ≤
      (#((A ×ˢ A).filter fun q ↦ q.1 + q.2 ∈ A ∧ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ)) :
    ∃ (D : V →ₗ[ZMod p] W) (z : W),
      β ^ 3 / (4 * ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊) *
          (Fintype.card V : ℝ) ≤
        (#(A.filter fun x ↦ φ x = D x + z) : ℝ) := by
  classical
  have hp_one : 1 ≤ p := Nat.Prime.one_lt (Fact.out : p.Prime) |>.le
  have : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hA_card_le : (#A : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ A
  have htri_le_sq :
      (#((A ×ˢ A).filter fun q ↦ q.1 + q.2 ∈ A ∧ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ) ≤
        (#A : ℝ) ^ 2 := by
    have hle : #((A ×ˢ A).filter fun q ↦ q.1 + q.2 ∈ A ∧ φ q.1 + φ q.2 = φ (q.1 + q.2)) ≤
        #A * #A := (Finset.card_filter_le _ _).trans_eq (Finset.card_product A A)
    rw [sq]
    exact_mod_cast hle
  have hA_ge : β * (Fintype.card V : ℝ) ≤ #A := by
    have h1 : (β * Fintype.card V) ^ 2 ≤ (#A : ℝ) ^ 2 := by
      calc (β * (Fintype.card V : ℝ)) ^ 2
          = β * (β * (Fintype.card V : ℝ) ^ 2) := by ring
        _ ≤ 1 * (β * (Fintype.card V : ℝ) ^ 2) := by gcongr
        _ ≤ (#A : ℝ) ^ 2 := by linarith
    rw [sq, sq] at h1; exact nonneg_le_nonneg_of_sq_le_sq (Nat.cast_nonneg _) h1
  have hA_pos : (0 : ℝ) < #A := lt_of_lt_of_le (by positivity) hA_ge
  have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hA_pos)
  let Γ : Finset (V × W) := A.image fun x ↦ (x, φ x)
  have hΓ_card : #Γ = #A := Finset.card_image_of_injective A fun x₁ x₂ h ↦
    congrArg Prod.fst h
  have hΓ_ne : Γ.Nonempty := hA_ne.image _
  have hΓ_tors : ∀ w ∈ Γ, p • w = 0 := by
    intro w _
    have hsmul : (p : ZMod p) • w = 0 := by simp
    rwa [Nat.cast_smul_eq_nsmul] at hsmul
  have hΓ_triples : β * (#Γ : ℝ) ^ 2 ≤
      (#((Γ ×ˢ Γ).filter fun q ↦ q.1 + q.2 ∈ Γ) : ℝ) := by
    have hinj_tri :
        #((A ×ˢ A).filter fun q ↦ q.1 + q.2 ∈ A ∧ φ q.1 + φ q.2 = φ (q.1 + q.2)) ≤
          #((Γ ×ˢ Γ).filter fun q ↦ q.1 + q.2 ∈ Γ) := by
      refine Finset.card_le_card_of_injOn (fun q ↦ ((q.1, φ q.1), (q.2, φ q.2))) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨⟨Finset.mem_image_of_mem _ hq.1.1, Finset.mem_image_of_mem _ hq.1.2⟩, ?_⟩
        rw [Finset.mem_image]
        exact ⟨q.1 + q.2, hq.2.1, by ext <;> simp [hq.2.2]⟩
      · intro q₁ _ q₂ _ h
        dsimp at h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hq1 : q₁.1 = q₂.1 := (Prod.mk.inj h1).1
        have hq2 : q₁.2 = q₂.2 := (Prod.mk.inj h2).1
        cases q₁; cases q₂; dsimp at hq1 hq2; subst hq1; subst hq2; rfl
    have hAsq : (#Γ : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      rw [hΓ_card]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hA_card_le 2
    calc β * (#Γ : ℝ) ^ 2
        ≤ β * (Fintype.card V : ℝ) ^ 2 := by gcongr
      _ ≤ (#((A ×ˢ A).filter fun q ↦ q.1 + q.2 ∈ A ∧ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ) :=
          htriples
      _ ≤ (#((Γ ×ˢ Γ).filter fun q ↦ q.1 + q.2 ∈ Γ) : ℝ) := by exact_mod_cast hinj_tri
  obtain ⟨Γ', hΓ'Γ, hΓ'ne, hΓ'lb, hΓ'sub⟩ :=
    PaperLib.Finset.exists_subset_card_addSubgroupClosure_le_of_additive_triples
      hΓ_ne hp_one hΓ_tors hβ_pos hβ_le hΓ_triples
  exact exists_affine_linearMap_of_bounded_closure A φ hβ_pos hp_one hA_ge rfl
    hΓ_tors hΓ'Γ hΓ'ne hΓ'lb hΓ'sub

/-- **Random-Hyperplane Shift Elimination over $\mathbb{F}_p$**: on a finite nontrivial
`ZMod p`-vector space $V$, if $\phi : V \to W$ agrees with an affine map $x \mapsto D x + z$ on at
least $\delta |V|$ elements ($\delta \ge 0$), then there exists a genuine `ZMod p`-linear map
$D' : V \toₗ[\mathrm{ZMod}\,p] W$ agreeing with $\phi$ on at least $\frac{\delta}{2 p} |V|$
elements. -/
theorem exists_linearMap_of_affine_agreement {p : ℕ} [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [Nontrivial V]
    [AddCommGroup W] [Module (ZMod p) W] [DecidableEq W]
    (φ : V → W) (D : V →ₗ[ZMod p] W) (z : W) {δ : ℝ}
    (hagree : δ * (Fintype.card V : ℝ) ≤
      (#(Finset.univ.filter fun x : V ↦ φ x = D x + z) : ℝ)) :
    ∃ D' : V →ₗ[ZMod p] W,
      δ / (2 * p) * (Fintype.card V : ℝ) ≤
        (#(Finset.univ.filter fun x : V ↦ φ x = D' x) : ℝ) := by
  classical
  have hp_gt1 : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt δ 0 with hδ0 | _
  · refine ⟨0, ?_⟩
    have hle : δ / (2 * p) * (Fintype.card V : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hδ0 (by positivity))
        (Nat.cast_nonneg _)
    exact hle.trans (Nat.cast_nonneg _)
  let E : Finset V := Finset.univ.filter fun x : V ↦ φ x = D x + z
  let b := Module.Basis.ofVectorSpace (ZMod p) V
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) V
  have _ : Finite ι := Finite.of_injective (⇑b) b.injective
  have _ : Fintype ι := Fintype.ofFinite ι
  let reprL : V →ₗ[ZMod p] (ι → ZMod p) :=
    (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) ι).toLinearMap.comp b.repr.toLinearMap
  have hrepr_inj : Function.Injective reprL :=
    (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) ι).injective.comp b.repr.injective
  by_cases hE1 : #E ≤ 1
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
    have hux₀ : reprL x₀ ≠ 0 := fun h ↦ hx₀ (hrepr_inj (by simpa using h))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hux₀
    let fn : V →ₗ[ZMod p] ZMod p :=
      { toFun := fun v ↦ (reprL v i₀) * (reprL x₀ i₀)⁻¹
        map_add' := fun v₁ v₂ ↦ by simp [add_mul]
        map_smul' := fun r v ↦ by simp [mul_assoc] }
    let D' : V →ₗ[ZMod p] W := LinearMap.smulRight fn (φ x₀)
    refine ⟨D', ?_⟩
    have hmatch : x₀ ∈ Finset.univ.filter (fun x : V ↦ φ x = D' x) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change φ x₀ = (reprL x₀ i₀ * (reprL x₀ i₀)⁻¹) • φ x₀
      rw [mul_inv_cancel₀ hi₀, one_smul]
    have hcard_ge1 : (1 : ℝ) ≤ (#(Finset.univ.filter fun x : V ↦ φ x = D' x) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x₀, hmatch⟩
    have hδV_le1 : δ * (Fintype.card V : ℝ) ≤ 1 :=
      hagree.trans (by exact_mod_cast hE1)
    have h2p_ge1 : (1 : ℝ) ≤ 2 * p := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp_gt1
      linarith
    calc δ / (2 * p) * (Fintype.card V : ℝ)
        = (δ * Fintype.card V) / (2 * p) := by ring
      _ ≤ 1 / (2 * p) := by gcongr
      _ ≤ 1 := div_le_one_of_le₀ h2p_ge1 (by positivity)
      _ ≤ (#(Finset.univ.filter fun x : V ↦ φ x = D' x) : ℝ) := hcard_ge1
  · have : 1 < #E := not_le.mp hE1
    let E' : Finset V := E.erase 0
    have hE'_card : (#E : ℝ) / 2 ≤ #E' := by
      have hsub : #E - 1 ≤ #E' := Finset.pred_card_le_card_erase
      have h2 : #E ≤ 2 * (#E - 1) := by omega
      have h2' : (#E : ℝ) ≤ 2 * (#E' : ℝ) := by
        exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 hsub)
      linarith
    let D_c (c : ι → ZMod p) : V →ₗ[ZMod p] W :=
      D + LinearMap.smulRight
        { toFun := fun v ↦ dotProduct c (reprL v)
          map_add' := fun v₁ v₂ ↦ by simp [dotProduct_add]
          map_smul' := fun r v ↦ by simp [dotProduct_smul, smul_eq_mul] } z
    have hdouble :
        (#E' : ℝ) * ((Fintype.card (ι → ZMod p) : ℝ) / p) =
          ∑ c : ι → ZMod p,
            (#(E'.filter fun x ↦ dotProduct c (reprL x) = 1) : ℝ) := by
      have hswap :
          (∑ c : ι → ZMod p, #(E'.filter fun x ↦ dotProduct c (reprL x) = 1)) =
            ∑ x ∈ E', #(Finset.univ.filter fun c : ι → ZMod p ↦ dotProduct c (reprL x) = 1) := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hx_term : ∀ x ∈ E',
          (#(Finset.univ.filter fun c : ι → ZMod p ↦ dotProduct c (reprL x) = 1) : ℝ) =
            (Fintype.card (ι → ZMod p) : ℝ) / p := by
        intro x hx
        have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
        have hux : reprL x ≠ 0 := fun h ↦ hx0 (hrepr_inj (by simpa using h))
        have hmul := card_dotProduct_eq_one hux
        have hmul_r : (p : ℝ) *
            (#(Finset.univ.filter fun c : ι → ZMod p ↦ dotProduct c (reprL x) = 1) : ℝ) =
              Fintype.card (ι → ZMod p) := by exact_mod_cast hmul
        exact (eq_div_iff hp_pos.ne').mpr (by linarith)
      have hcast :
          (∑ c : ι → ZMod p, (#(E'.filter fun x ↦ dotProduct c (reprL x) = 1) : ℝ)) =
            ∑ x ∈ E',
              (#(Finset.univ.filter fun c : ι → ZMod p ↦ dotProduct c (reprL x) = 1) : ℝ) := by
        exact_mod_cast hswap
      rw [hcast, Finset.sum_congr rfl hx_term, Finset.sum_const, nsmul_eq_mul]
    have hex_c : ∃ c : ι → ZMod p,
        (#E' : ℝ) / p ≤ (#(E'.filter fun x ↦ dotProduct c (reprL x) = 1) : ℝ) := by
      by_contra! hlt
      have hsum_lt :
          ∑ c : ι → ZMod p, (#(E'.filter fun x ↦ dotProduct c (reprL x) = 1) : ℝ) <
            (Fintype.card (ι → ZMod p) : ℝ) * ((#E' : ℝ) / p) := by
        calc ∑ c : ι → ZMod p, (#(E'.filter fun x ↦ dotProduct c (reprL x) = 1) : ℝ)
            < ∑ _c : ι → ZMod p, (#E' : ℝ) / p :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ hlt c
          _ = (Fintype.card (ι → ZMod p) : ℝ) * ((#E' : ℝ) / p) := by simp
      have hcomm : (#E' : ℝ) * ((Fintype.card (ι → ZMod p) : ℝ) / p) =
          (Fintype.card (ι → ZMod p) : ℝ) * ((#E' : ℝ) / p) := by ring
      linarith [hdouble, hcomm]
    obtain ⟨c, hc⟩ := hex_c
    refine ⟨D_c c, ?_⟩
    have hsub_match :
        E'.filter (fun x ↦ dotProduct c (reprL x) = 1) ⊆
          Finset.univ.filter (fun x : V ↦ φ x = D_c c x) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxE', hdot⟩
      have hxE : x ∈ E := Finset.mem_of_mem_erase hxE'
      have hφx : φ x = D x + z := (Finset.mem_filter.mp hxE).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      simp [D_c, hdot, hφx]
    calc δ / (2 * p) * (Fintype.card V : ℝ)
        = (δ * Fintype.card V) / (2 * p) := by ring
      _ ≤ (#E : ℝ) / (2 * p) := by gcongr
      _ = ((#E : ℝ) / 2) / p := by ring
      _ ≤ (#E' : ℝ) / p := by gcongr
      _ ≤ (#(E'.filter fun x ↦ dotProduct c (reprL x) = 1) : ℝ) := hc
      _ ≤ (#(Finset.univ.filter fun x : V ↦ φ x = D_c c x) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_match

/-- **Dimension-Independent Elementary Abelian Homomorphism Stability**: for any prime $p$, any
finite `ZMod p`-vector space $V$, and any `ZMod p`-vector space $W$, if $\phi : V \to W$ satisfies
$\#\{(x, y) \in V \times V \mid \phi(x) + \phi(y) = \phi(x + y)\} \ge \beta |V|^2$ ($0 < \beta \le
1$), then with $K = (4096 \, \beta^{-8})^2$ there exists a `ZMod p`-linear map
$D' : V \toₗ[\mathrm{ZMod}\,p] W$ such that
$\#\{x \in V \mid \phi(x) = D' x\} \ge
\frac{\beta^3}{8 p K^2 p^{\lfloor K^4 \rfloor_+}} |V|$. -/
theorem exists_linearMap_of_near_add {p : ℕ} [Fact p.Prime]
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod p) W] [DecidableEq W]
    (φ : V → W) {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hadd : β * (Fintype.card V : ℝ) ^ 2 ≤
      (#((Finset.univ : Finset (V × V)).filter fun q ↦ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ)) :
    ∃ D' : V →ₗ[ZMod p] W,
      β ^ 3 / (8 * p * ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊) *
          (Fintype.card V : ℝ) ≤
        (#(Finset.univ.filter fun x : V ↦ φ x = D' x) : ℝ) := by
  classical
  have hp_gt1 : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
  by_cases hnt : Nontrivial V
  · have _ : Nontrivial V := hnt
    have htri :
        β * (Fintype.card V : ℝ) ^ 2 ≤
          (#(((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter fun q ↦
              q.1 + q.2 ∈ (Finset.univ : Finset V) ∧ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ) := by
      simpa [Finset.univ_product_univ] using hadd
    obtain ⟨D, z, hDz⟩ :=
      exists_affine_linearMap_of_additive_triples (p := p)
        (Finset.univ : Finset V) φ hβ_pos hβ_le htri
    obtain ⟨D', hD'⟩ := exists_linearMap_of_affine_agreement φ D z hDz
    refine ⟨D', ?_⟩
    exact (le_of_eq (by ring)).trans hD'
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have _ : Subsingleton V := hnt
    have _ : Unique V := uniqueOfSubsingleton (0 : V)
    refine ⟨0, ?_⟩
    have hcard_pos :
        0 < #((Finset.univ : Finset (V × V)).filter fun q ↦ φ q.1 + φ q.2 = φ (q.1 + q.2)) := by
      have hpos : (0 : ℝ) <
          (#((Finset.univ : Finset (V × V)).filter fun q ↦ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ) :=
        lt_of_lt_of_le (by
          have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
          positivity) hadd
      exact Nat.cast_pos.mp hpos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard_pos
    have hq0 : q = (0, 0) := Subsingleton.elim _ _
    have hφ00 : φ 0 + φ 0 = φ 0 := by
      have h := (Finset.mem_filter.mp hq).2
      simpa [hq0] using h
    have hφ0 : φ 0 = 0 := by simpa using congrArg (· - φ 0) hφ00
    have hmatch : (Finset.univ.filter fun x : V ↦ φ x = (0 : V →ₗ[ZMod p] W) x) = Finset.univ := by
      ext x
      simp [Subsingleton.elim x 0, hφ0]
    rw [hmatch, Finset.card_univ]
    have hβ3 : β ^ 3 ≤ 1 := pow_le_one₀ hβ_pos.le hβ_le
    have hK_ge1 : (1 : ℝ) ≤ ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊ := by
      have hβ8 : β ^ 8 ≤ 1 := pow_le_one₀ hβ_pos.le hβ_le
      have h1 : 1 ≤ 4096 / β ^ 8 := (one_le_div (by positivity)).mpr (by linarith)
      have h2 : (1 : ℝ) ≤ ((4096 / β ^ 8) ^ 2) ^ 2 := one_le_pow₀ (one_le_pow₀ h1)
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊ :=
        one_le_pow₀ (by exact_mod_cast hp_gt1.le)
      nlinarith
    have hden_ge1 :
        (1 : ℝ) ≤ 8 * p * ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊ := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_gt1
      nlinarith
    have hfrac_le1 :
        β ^ 3 / (8 * p * ((4096 / β ^ 8) ^ 2) ^ 2 * (p : ℝ) ^ ⌊((4096 / β ^ 8) ^ 2) ^ 4⌋₊) ≤ 1 :=
      div_le_one_of_le₀ (hβ3.trans hden_ge1) (by positivity)
    simpa using mul_le_mul_of_nonneg_right hfrac_le1 (Nat.cast_nonneg (Fintype.card V))

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for Ruzsa's bounded-torsion Freiman theorem on
$(\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2)$ (`[Nontrivial]` carrier of exponent $2$). -/
private theorem ruzsa_bounded_torsion_witness_f2 :
    ∃ (A : Finset (Fin 2 → ZMod 2)),
      Nontrivial (Fin 2 → ZMod 2) ∧
      A.Nonempty ∧
      (∀ a ∈ A, 2 • a = 0) ∧
      (#(A + A) : ℝ) ≤ 2 * #A ∧
      (Nat.card (AddSubgroup.closure (A : Set (Fin 2 → ZMod 2))) : ℝ) ≤
        (2 : ℝ) ^ 2 * (2 : ℝ) ^ ⌊(2 : ℝ) ^ 4⌋₊ * #A := by
  let e₀ : Fin 2 → ZMod 2 := ![1, 0]
  let e₁ : Fin 2 → ZMod 2 := ![0, 1]
  let A : Finset (Fin 2 → ZMod 2) := {0, e₀, e₁}
  have hnt : Nontrivial (Fin 2 → ZMod 2) :=
    ⟨⟨0, e₀, fun h ↦ by simpa [e₀] using congrFun h 0⟩⟩
  have hA_ne : A.Nonempty := ⟨0, by simp [A]⟩
  have htors : ∀ a ∈ A, 2 • a = 0 := by
    intro a _
    ext i
    have hz : ∀ z : ZMod 2, 2 • z = 0 := by decide
    exact hz (a i)
  have hcardA : #A = 3 := by decide
  have hcardAA : #(A + A) ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
  have hadd : (#(A + A) : ℝ) ≤ 2 * #A := by
    rw [hcardA]
    push_cast
    have : (#(A + A) : ℝ) ≤ 4 := by exact_mod_cast hcardAA
    linarith
  exact ⟨A, hnt, hA_ne, htors, hadd,
    PaperLib.Finset.card_addSubgroupClosure_le_of_nsmul_eq_zero hA_ne
      (by norm_num) htors (by norm_num) hadd⟩

/-- Concrete non-vacuity witness for `PaperLib.QuadraticFourier.exists_linearMap_of_near_add` on a
nonlinear perturbation of the identity map on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$. -/
private theorem exists_linearMap_of_near_add_witness_f2 :
    ∃ (φ : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2))
      (D' : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      (∃ x y, φ (x + y) ≠ φ x + φ y) ∧
      (1 / 4 : ℝ) * (Fintype.card (Fin 2 → ZMod 2) : ℝ) ^ 2 ≤
        (#((Finset.univ : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).filter
            fun q ↦ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ) ∧
      0 < #(Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ φ x = D' x) := by
  let φ : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) :=
    fun x ↦ if x = ![1, 1] then 0 else x
  have hnonlin : ∃ x y : Fin 2 → ZMod 2, φ (x + y) ≠ φ x + φ y := by
    refine ⟨![1, 0], ![0, 1], ?_⟩
    decide
  have htri : (1 / 4 : ℝ) * (Fintype.card (Fin 2 → ZMod 2) : ℝ) ^ 2 ≤
      (#((Finset.univ : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).filter
          fun q ↦ φ q.1 + φ q.2 = φ (q.1 + q.2)) : ℝ) := by
    have hcardV : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
    have hcnt : #((Finset.univ : Finset ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))).filter
        fun q ↦ φ q.1 + φ q.2 = φ (q.1 + q.2)) = 10 := by decide
    rw [hcardV, hcnt]
    norm_num
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D', hD'⟩ :=
    exists_linearMap_of_near_add (p := 2) φ (β := 1 / 4) (by norm_num) (by norm_num) htri
  have hpos_r : (0 : ℝ) < #(Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ φ x = D' x) := by
    refine lt_of_lt_of_le ?_ hD'
    have : (0 : ℝ) < Fintype.card (Fin 2 → ZMod 2) :=
      Nat.cast_pos.mpr Fintype.card_pos
    positivity
  exact ⟨φ, D', hnonlin, htri, Nat.cast_pos.mp hpos_r⟩

end VectorSpaceExtraction

end PaperLib.QuadraticFourier
