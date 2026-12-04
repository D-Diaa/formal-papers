module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Scherk's Addition Theorem

This module formalizes Scherk's addition and multiplication theorem for finite subsets of arbitrary
commutative groups via Dyson's `e`-transform and strong induction, together with its iterated
`Finset`-indexed and `Fin k`-indexed generalizations, finite-group and cyclic `ZMod n`
specializations, and tightness and hypothesis-sharpness witnesses.

1. **Binary Scherk theorem (`Finset.scherk_mul`, `Finset.scherk_add`)**: for finite subsets `A, B`
   of a commutative group `G` containing the identity `1` (resp. `0`) such that `a * b = 1`
   (resp. `a + b = 0`) with `a ∈ A` and `b ∈ B` forces `a = 1 ∧ b = 1` (resp. `a = 0 ∧ b = 0`),
   we prove `#A + #B - 1 ≤ #(A * B)` (resp. `#(A + B)`), without assuming finiteness of `G`.
   We also derive the unique-product shifted variant (`Finset.scherk_mul_of_unique_mul`,
   `Finset.scherk_add_of_unique_add`).
2. **Iterated Scherk theorem (`Finset.scherk_prod`, `Finset.scherk_sum`, `Finset.scherk_prod_fin`,
   `Finset.scherk_sum_fin`)**: for a finite family `(B i)_{i ∈ s}` of finite subsets containing `1`
   (resp. `0`) whose sole identity-product (resp. zero-sum) choice in `∏ i ∈ s, B i` is the
   constant identity function, `∑ i ∈ s, (#(B i) - 1) + 1 ≤ #(s.prod B)` (resp. `#(s.sum B)`).
3. **Finite-group and `ZMod n` specializations (`Finset.scherk_mul_finite`,
   `Finset.scherk_add_finite`, `Finset.scherk_prod_finite`, `Finset.scherk_sum_finite`,
   `ZMod.scherk`, `ZMod.scherk_sum`)**: finite-group and modular `min`-bounded formulations
   guarding `Nat.card G` and `ZMod.card` with `[Finite G]` and `[NeZero n]`.
4. **Tightness and necessity witnesses (`ZMod.scherk_tight_witness`,
   `ZMod.scherk_sum_tight_witness`, `ZMod.not_scherk_of_nonunique_zero`,
   `ZMod.not_scherk_of_zero_notMem`)**: concrete non-vacuity and sharpness witnesses in `ZMod 7`,
   together with counterexamples in `ZMod 4` showing that neither uniqueness of the zero
   representation nor membership `0 ∈ A` can be dropped.

## Main declarations

- `Finset.scherk_mul`, `Finset.scherk_add`: binary Scherk theorem via the Dyson `e`-transform.
- `Finset.scherk_mul_of_unique_mul`, `Finset.scherk_add_of_unique_add`: shifted unique-product and
  unique-sum forms of Scherk's theorem.
- `Finset.scherk_prod`, `Finset.scherk_sum`, `Finset.scherk_prod_fin`, `Finset.scherk_sum_fin`:
  iterated Scherk theorem over `s : Finset ι` and `Fin k`.
- `Finset.scherk_mul_finite`, `Finset.scherk_add_finite`, `Finset.scherk_prod_finite`,
  `Finset.scherk_sum_finite`: finite-group `min (Nat.card G) ...` forms.
- `ZMod.scherk`, `ZMod.scherk_sum`: cyclic modular `min n ...` specializations for `[NeZero n]`.
- `ZMod.scherk_tight_witness`, `ZMod.scherk_sum_tight_witness`, `ZMod.not_scherk_of_nonunique_zero`,
  `ZMod.not_scherk_of_zero_notMem`: tightness and hypothesis-sharpness witnesses.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### 1. Dyson e-transform and Scherk's theorem -/

section CommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G]

omit [DecidableEq G] in
@[to_additive]
private lemma exists_mem_mul_notMem_of_two_le {A B : Finset G} (hA : (1 : G) ∈ A)
    (hB : (1 : G) ∈ B) (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1)
    (hB_ge : 2 ≤ #B) :
    ∃ x ∈ A, ∃ b ∈ B, x * b ∉ A := by
  classical
  by_contra hclosed
  push Not at hclosed
  have hB_erase : (B.erase 1).Nonempty := by
    rw [← card_pos, card_erase_of_mem hB]
    omega
  obtain ⟨b₀, hb₀_erase⟩ := hB_erase
  obtain ⟨hb₀_ne, hb₀_mem⟩ := mem_erase.mp hb₀_erase
  have himg_sub : A.image (· * b₀) ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hclosed x hx b₀ hb₀_mem
  have himg_eq : A.image (· * b₀) = A :=
    eq_of_subset_of_card_le himg_sub
      (le_of_eq (card_image_of_injective A (mul_left_injective b₀)).symm)
  have h1_mem : (1 : G) ∈ A.image (· * b₀) := by rwa [himg_eq]
  obtain ⟨a, ha, hab⟩ := mem_image.mp h1_mem
  exact hb₀_ne (huniq a ha b₀ hb₀_mem hab).2

@[to_additive]
private lemma card_union_mul_image_card_filter {A B : Finset G} (x : G) :
    #(A ∪ B.image (x * ·)) + #(B.filter (x * · ∈ A)) = #A + #B := by
  have hinter : A ∩ B.image (x * ·) = (B.filter (x * · ∈ A)).image (x * ·) := by
    ext z
    simp only [mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨hzA, b, hbB, rfl⟩
      exact ⟨b, ⟨hbB, hzA⟩, rfl⟩
    · rintro ⟨b, ⟨hbB, hxbA⟩, rfl⟩
      exact ⟨hxbA, b, hbB, rfl⟩
  have hcard_un := card_union_add_card_inter A (B.image (x * ·))
  rw [hinter, card_image_of_injective B (mul_right_injective x),
    card_image_of_injective (B.filter (x * · ∈ A)) (mul_right_injective x)] at hcard_un
  exact hcard_un

@[to_additive]
private lemma union_image_mul_filter_subset {A B : Finset G} (x : G) :
    (A ∪ B.image (x * ·)) * B.filter (x * · ∈ A) ⊆ A * B := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
  obtain ⟨hvB, hxvA⟩ := mem_filter.mp hv
  rcases mem_union.mp hu with huA | huimg
  · exact mul_mem_mul huA hvB
  · obtain ⟨b, hbB, rfl⟩ := mem_image.mp huimg
    rw [mul_right_comm]
    exact mul_mem_mul hxvA hbB

@[to_additive]
private lemma dysonETransform_unique_one {A B : Finset G} {x : G} (hx : x ∈ A)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    ∀ u ∈ A ∪ B.image (x * ·), ∀ v ∈ B.filter (x * · ∈ A), u * v = 1 → u = 1 ∧ v = 1 := by
  intro u hu v hv huv
  obtain ⟨hvB, hxvA⟩ := mem_filter.mp hv
  rcases mem_union.mp hu with huA | huimg
  · exact huniq u huA v hvB huv
  · obtain ⟨b, hbB, rfl⟩ := mem_image.mp huimg
    rw [mul_right_comm] at huv
    obtain ⟨hxv1, hb1⟩ := huniq (x * v) hxvA b hbB huv
    obtain ⟨hx1, hv1⟩ := huniq x hx v hvB hxv1
    simp [hx1, hb1, hv1]

@[to_additive]
private lemma scherk_mul_aux :
    ∀ n : ℕ, ∀ {A B : Finset G}, #B = n → (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) →
      #A + #B - 1 ≤ #(A * B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hcard hA hB huniq
    rcases le_or_gt n 1 with hn1 | hn2
    · have hA_le_AB : #A ≤ #(A * B) := card_le_card (subset_mul_left A hB)
      omega
    · obtain ⟨x, hxA, b₀, hb₀B, hxb₀⟩ :=
        exists_mem_mul_notMem_of_two_le hA hB huniq (hcard ▸ hn2)
      let A' : Finset G := A ∪ B.image (x * ·)
      let B' : Finset G := B.filter (x * · ∈ A)
      have hB'_sub : B' ⊂ B := by
        rw [ssubset_iff_subset_ne]
        refine ⟨filter_subset _ _, fun hEq ↦ hxb₀ ?_⟩
        have hb₀B' : b₀ ∈ B' := hEq ▸ hb₀B
        exact (mem_filter.mp hb₀B').2
      have hB'_lt : #B' < n := hcard ▸ card_lt_card hB'_sub
      have hA' : (1 : G) ∈ A' := mem_union_left _ hA
      have hB' : (1 : G) ∈ B' := mem_filter.mpr ⟨hB, by simpa only [mul_one] using hxA⟩
      have huniq' : ∀ u ∈ A', ∀ v ∈ B', u * v = 1 → u = 1 ∧ v = 1 :=
        dysonETransform_unique_one hxA huniq
      have h_ih := ih #B' hB'_lt rfl hA' hB' huniq'
      have hcard_sum : #A' + #B' = #A + #B := card_union_mul_image_card_filter x
      have hmul_le : #(A' * B') ≤ #(A * B) :=
        card_le_card (union_image_mul_filter_subset x)
      omega

/-- **Scherk's multiplication theorem**: for finite subsets `A, B` of a commutative group `G`
containing `1` such that `a * b = 1` (`a ∈ A`, `b ∈ B`) forces `a = 1` and `b = 1`, the product
set satisfies `#A + #B - 1 ≤ #(A * B)`. -/
@[to_additive
/-- **Scherk's addition theorem**: for finite subsets `A, B` of an additive commutative group `G`
containing `0` such that `a + b = 0` (`a ∈ A`, `b ∈ B`) forces `a = 0` and `b = 0`, the sumset
satisfies `#A + #B - 1 ≤ #(A + B)`. -/]
theorem scherk_mul {A B : Finset G} (hA : (1 : G) ∈ A) (hB : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    #A + #B - 1 ≤ #(A * B) :=
  scherk_mul_aux #B rfl hA hB huniq

/-- Shifted form of Scherk's multiplication theorem: if `A, B` are finite subsets of a commutative
group `G` and `(a₀, b₀) ∈ A × B` is the unique pair in `A × B` with product `a₀ * b₀`, then
`#A + #B - 1 ≤ #(A * B)`. -/
@[to_additive
/-- Shifted form of Scherk's addition theorem: if `A, B` are finite subsets of an additive
commutative group `G` and `(a₀, b₀) ∈ A × B` is the unique pair in `A × B` with sum `a₀ + b₀`,
then `#A + #B - 1 ≤ #(A + B)`. -/]
theorem scherk_mul_of_unique_mul {A B : Finset G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀ ∧ b = b₀) :
    #A + #B - 1 ≤ #(A * B) := by
  let A₁ : Finset G := A.image (a₀⁻¹ * ·)
  let B₁ : Finset G := B.image (b₀⁻¹ * ·)
  have hA₁ : (1 : G) ∈ A₁ := mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
  have hB₁ : (1 : G) ∈ B₁ := mem_image.mpr ⟨b₀, hb₀, inv_mul_cancel b₀⟩
  have huniq₁ : ∀ u ∈ A₁, ∀ v ∈ B₁, u * v = 1 → u = 1 ∧ v = 1 := by
    rintro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    have hab : a * b = a₀ * b₀ := by
      have hmul := congrArg (fun z ↦ (a₀ * b₀) * z) huv
      simp only [mul_one] at hmul
      calc a * b = (a₀ * b₀) * ((a₀⁻¹ * a) * (b₀⁻¹ * b)) := by
              rw [mul_mul_mul_comm a₀ b₀ (a₀⁻¹ * a) (b₀⁻¹ * b),
                mul_inv_cancel_left, mul_inv_cancel_left]
        _ = a₀ * b₀ := hmul
    obtain ⟨rfl, rfl⟩ := huniq a ha b hb hab
    exact ⟨inv_mul_cancel a, inv_mul_cancel b⟩
  have hbound := scherk_mul hA₁ hB₁ huniq₁
  have hcardA : #A₁ = #A := card_image_of_injective A (mul_right_injective a₀⁻¹)
  have hcardB : #B₁ = #B := card_image_of_injective B (mul_right_injective b₀⁻¹)
  have hprod : A₁ * B₁ = (A * B).image ((a₀ * b₀)⁻¹ * ·) := by
    ext z
    simp only [A₁, B₁, mem_mul, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a * b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
      rw [mul_inv, mul_mul_mul_comm]
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      refine ⟨a₀⁻¹ * a, ⟨a, ha, rfl⟩, b₀⁻¹ * b, ⟨b, hb, rfl⟩, ?_⟩
      rw [mul_inv, mul_mul_mul_comm]
  have hcard_prod : #(A₁ * B₁) = #(A * B) := by
    rw [hprod, card_image_of_injective (A * B) (mul_right_injective (a₀ * b₀)⁻¹)]
  rwa [hcardA, hcardB, hcard_prod] at hbound

end CommGroup

/-! ### 2. Iterated Scherk theorem -/

section Iterated

variable {ι G : Type*} [CommGroup G] [DecidableEq G]

@[to_additive]
private lemma one_mem_prod_of_forall {s : Finset ι} {B : ι → Finset G}
    (hB : ∀ i ∈ s, (1 : G) ∈ B i) : (1 : G) ∈ s.prod B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    simpa only [mul_one] using mul_mem_mul (hB a (mem_insert_self a s))
      (ih fun i hi ↦ hB i (mem_insert_of_mem hi))

@[to_additive]
private lemma mem_prod_iff_exists_fun {s : Finset ι} {B : ι → Finset G} {y : G} :
    y ∈ s.prod B ↔ ∃ f : ι → G, (∀ i ∈ s, f i ∈ B i) ∧ ∏ i ∈ s, f i = y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
    simp only [prod_empty, mem_one, notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    exact ⟨fun hy ↦ ⟨fun _ ↦ 1, hy.symm⟩, fun ⟨_, hf⟩ ↦ hf.symm⟩
  | insert a s ha ih =>
    rw [prod_insert ha]
    constructor
    · intro hy
      obtain ⟨x, hx, z, hz, rfl⟩ := mem_mul.mp hy
      obtain ⟨g, hg, hgz⟩ := (ih (y := z)).mp hz
      refine ⟨fun i ↦ if i = a then x else g i, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | his
        · simp [hx]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [hne, hg i his]
      · rw [prod_insert ha]
        simp only [ite_true]
        have hcongr : ∏ i ∈ s, (if i = a then x else g i) = ∏ i ∈ s, g i := by
          refine prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [hne]
        rw [hcongr, hgz]
    · rintro ⟨f, hf, rfl⟩
      rw [prod_insert ha]
      refine mul_mem_mul (hf a (mem_insert_self a s)) ?_
      exact (ih (y := ∏ i ∈ s, f i)).mpr ⟨f, fun i hi ↦ hf i (mem_insert_of_mem hi), rfl⟩

/-- **Iterated Scherk multiplication theorem**: for a finite family `(B i)_{i ∈ s}` of finite
subsets of a commutative group `G` each containing `1`, if the only choice `(f i)_{i ∈ s}` with
`f i ∈ B i` and `∏ i ∈ s, f i = 1` is `f i = 1` for all `i ∈ s`, then
`∑ i ∈ s, (#(B i) - 1) + 1 ≤ #(∏ i ∈ s, B i)`. -/
@[to_additive
/-- **Iterated Scherk addition theorem**: for a finite family `(B i)_{i ∈ s}` of finite subsets of
an additive commutative group `G` each containing `0`, if the only choice `(f i)_{i ∈ s}` with
`f i ∈ B i` and `∑ i ∈ s, f i = 0` is `f i = 0` for all `i ∈ s`, then
`∑ i ∈ s, (#(B i) - 1) + 1 ≤ #(∑ i ∈ s, B i)`. -/]
theorem scherk_prod {s : Finset ι} {B : ι → Finset G} (hB : ∀ i ∈ s, (1 : G) ∈ B i)
    (huniq : ∀ f : ι → G, (∀ i ∈ s, f i ∈ B i) → ∏ i ∈ s, f i = 1 → ∀ i ∈ s, f i = 1) :
    ∑ i ∈ s, (#(B i) - 1) + 1 ≤ #(s.prod B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haB : (1 : G) ∈ B a := hB a (mem_insert_self a s)
    have hsB : ∀ i ∈ s, (1 : G) ∈ B i := fun i hi ↦ hB i (mem_insert_of_mem hi)
    have huniq_s : ∀ g : ι → G, (∀ i ∈ s, g i ∈ B i) → ∏ i ∈ s, g i = 1 → ∀ i ∈ s, g i = 1 := by
      intro g hg hgprod i hi
      let f : ι → G := fun j ↦ if j = a then 1 else g j
      have hfB : ∀ j ∈ insert a s, f j ∈ B j := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hjs
        · simp [f, haB]
        · have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simp [f, hne, hg j hjs]
      have hfprod : ∏ j ∈ insert a s, f j = 1 := by
        rw [prod_insert ha]
        have hcongr : ∏ j ∈ s, f j = ∏ j ∈ s, g j := by
          refine prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [f, hne]
        rw [hcongr, hgprod]
        simp [f]
      have hres := huniq f hfB hfprod i (mem_insert_of_mem hi)
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simpa [f, hne] using hres
    have h_ih := ih hsB huniq_s
    have h1_prod : (1 : G) ∈ s.prod B := one_mem_prod_of_forall hsB
    have huniq_pair : ∀ x ∈ B a, ∀ y ∈ s.prod B, x * y = 1 → x = 1 ∧ y = 1 := by
      intro x hx y hy hxy
      obtain ⟨g, hg, rfl⟩ := mem_prod_iff_exists_fun.mp hy
      let f : ι → G := fun j ↦ if j = a then x else g j
      have hfB : ∀ j ∈ insert a s, f j ∈ B j := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hjs
        · simp [f, hx]
        · have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simp [f, hne, hg j hjs]
      have hfprod : ∏ j ∈ insert a s, f j = 1 := by
        rw [prod_insert ha]
        have hcongr : ∏ j ∈ s, f j = ∏ j ∈ s, g j := by
          refine prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [f, hne]
        rw [hcongr]
        simpa [f] using hxy
      have hf_one := huniq f hfB hfprod
      have hx1 : x = 1 := by simpa [f] using hf_one a (mem_insert_self a s)
      have hg1 : ∏ i ∈ s, g i = 1 := by
        refine prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        simpa [f, hne] using hf_one i (mem_insert_of_mem hi)
      exact ⟨hx1, hg1⟩
    have hstep : #(B a) + #(s.prod B) - 1 ≤ #(B a * ∏ i ∈ s, B i) :=
      scherk_mul haB h1_prod huniq_pair
    have hBa_pos : 1 ≤ #(B a) := card_pos.mpr ⟨1, haB⟩
    rw [sum_insert ha, prod_insert ha]
    omega

/-- **`Fin k`-indexed Scherk multiplication theorem**: specialization of `Finset.scherk_prod` to
`Finset.univ : Finset (Fin k)`. -/
@[to_additive
/-- **`Fin k`-indexed Scherk addition theorem**: specialization of `Finset.scherk_sum` to
`Finset.univ : Finset (Fin k)`. -/]
theorem scherk_prod_fin {k : ℕ} {B : Fin k → Finset G} (hB : ∀ i : Fin k, (1 : G) ∈ B i)
    (huniq : ∀ f : Fin k → G, (∀ i, f i ∈ B i) → ∏ i, f i = 1 → ∀ i, f i = 1) :
    ∑ i, (#(B i) - 1) + 1 ≤ #(∏ i, B i) :=
  scherk_prod (fun i _ ↦ hB i) fun f hf hprod i _ ↦ huniq f (fun j ↦ hf j (mem_univ j)) hprod i

end Iterated

/-! ### 3. Finite-group and `ZMod n` specializations -/

private lemma card_le_natCard_of_finite {G : Type*} [Finite G] (s : Finset G) :
    #s ≤ Nat.card G :=
  (Nat.card_eq_finsetCard s).symm.trans_le
    (Nat.card_le_card_of_injective (Subtype.val : s → G) Subtype.coe_injective)

section FiniteCommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G] [Finite G]

/-- Finite-group form of Scherk's multiplication theorem: in a finite commutative group `G`,
`min (Nat.card G) (#A + #B - 1) ≤ #(A * B)` whenever `1 ∈ A`, `1 ∈ B`, and `a * b = 1`
(`a ∈ A`, `b ∈ B`) forces `a = 1` and `b = 1`. -/
@[to_additive
/-- Finite-group form of Scherk's addition theorem: in a finite additive commutative group `G`,
`min (Nat.card G) (#A + #B - 1) ≤ #(A + B)` whenever `0 ∈ A`, `0 ∈ B`, and `a + b = 0`
(`a ∈ A`, `b ∈ B`) forces `a = 0` and `b = 0`. -/]
theorem scherk_mul_finite {A B : Finset G} (hA : (1 : G) ∈ A) (hB : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    min (Nat.card G) (#A + #B - 1) ≤ #(A * B) := by
  have hmain := scherk_mul hA hB huniq
  have hle : #A + #B - 1 ≤ Nat.card G := hmain.trans (card_le_natCard_of_finite (A * B))
  rwa [min_eq_right hle]

/-- Finite-group iterated form of Scherk's multiplication theorem: in a finite commutative group
`G`, `min (Nat.card G) (∑ i ∈ s, (#(B i) - 1) + 1) ≤ #(∏ i ∈ s, B i)`. -/
@[to_additive
/-- Finite-group iterated form of Scherk's addition theorem: in a finite additive commutative group
`G`, `min (Nat.card G) (∑ i ∈ s, (#(B i) - 1) + 1) ≤ #(∑ i ∈ s, B i)`. -/]
theorem scherk_prod_finite {ι : Type*} {s : Finset ι} {B : ι → Finset G}
    (hB : ∀ i ∈ s, (1 : G) ∈ B i)
    (huniq : ∀ f : ι → G, (∀ i ∈ s, f i ∈ B i) → ∏ i ∈ s, f i = 1 → ∀ i ∈ s, f i = 1) :
    min (Nat.card G) (∑ i ∈ s, (#(B i) - 1) + 1) ≤ #(s.prod B) := by
  have hmain := scherk_prod hB huniq
  have hle : ∑ i ∈ s, (#(B i) - 1) + 1 ≤ Nat.card G :=
    hmain.trans (card_le_natCard_of_finite (s.prod B))
  rwa [min_eq_right hle]

end FiniteCommGroup

end Finset

namespace ZMod

open scoped Finset

/-- **Scherk's theorem in `ZMod n`**: for `n ≥ 1` and finite subsets `A, B ⊆ ZMod n` containing `0`
such that `a + b = 0` (`a ∈ A`, `b ∈ B`) forces `a = 0` and `b = 0`,
`min n (#A + #B - 1) ≤ #(A + B)`. -/
theorem scherk {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (hA : (0 : ZMod n) ∈ A) (hB : (0 : ZMod n) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) :
    min n (#A + #B - 1) ≤ #(A + B) := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using Finset.scherk_add_finite hA hB huniq

/-- **Iterated Scherk theorem in `ZMod n`**: for `n ≥ 1` and a finite family `(B i)_{i ∈ s}` of
subsets of `ZMod n` containing `0` whose sole zero-sum choice `(f i)_{i ∈ s}` with `f i ∈ B i` is
identically `0`, `min n (∑ i ∈ s, (#(B i) - 1) + 1) ≤ #(∑ i ∈ s, B i)`. -/
theorem scherk_sum {ι : Type*} {n : ℕ} [NeZero n] {s : Finset ι} {B : ι → Finset (ZMod n)}
    (hB : ∀ i ∈ s, (0 : ZMod n) ∈ B i)
    (huniq : ∀ f : ι → ZMod n, (∀ i ∈ s, f i ∈ B i) → ∑ i ∈ s, f i = 0 → ∀ i ∈ s, f i = 0) :
    min n (∑ i ∈ s, (#(B i) - 1) + 1) ≤ #(s.sum B) := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using Finset.scherk_sum_finite hB huniq

/-! ### 4. Tightness and hypothesis-sharpness witnesses -/

/-- Tightness and non-vacuity witness for `ZMod.scherk` and `Finset.scherk_add` in `ZMod 7`:
`A = {0, 1, 2}` and `B = {0, 1, 2}` contain `0`, satisfy `#A = 3` and `#B = 3`, have `(0, 0)` as
the unique pair with `a + b = 0`, and achieve equality `#(A + B) = 5 = #A + #B - 1`. -/
theorem scherk_tight_witness :
    ∃ A B : Finset (ZMod 7),
      (0 : ZMod 7) ∈ A ∧ (0 : ZMod 7) ∈ B ∧ #A = 3 ∧ #B = 3 ∧
      (∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) ∧
      #(A + B) = 5 ∧ #(A + B) = #A + #B - 1 := by
  refine ⟨{0, 1, 2}, {0, 1, 2}, ?_⟩
  decide

/-- Tightness witness for the iterated theorem `ZMod.scherk_sum` and `Finset.scherk_sum_fin` in
`ZMod 7`: three copies of `{0, 1}` contain `0`, admit only the all-zero sum solution, and achieve
`#(∑ i : Fin 3, B i) = 4 = ∑ i : Fin 3, (#(B i) - 1) + 1`. -/
theorem scherk_sum_tight_witness :
    ∃ B : Fin 3 → Finset (ZMod 7),
      (∀ i, (0 : ZMod 7) ∈ B i) ∧
      (∀ f : Fin 3 → ZMod 7, (∀ i, f i ∈ B i) → ∑ i, f i = 0 → ∀ i, f i = 0) ∧
      #(∑ i, B i) = 4 ∧ #(∑ i, B i) = ∑ i, (#(B i) - 1) + 1 := by
  refine ⟨fun _ ↦ {0, 1}, fun _ ↦ by simp, ?_, by decide, by decide⟩
  intro f hf hsum
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  have hall : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rw [h0, h1, h2] at hsum <;> first | exact ⟨h0, h1, h2⟩ | exact absurd hsum (by decide)
  rintro ⟨_ | _ | _ | k, hk⟩
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2
  · omega

/-- Sharpness counterexample showing uniqueness of `0 = a + b` is necessary in Scherk's theorem:
in `ZMod 4`, `A = {0, 2}` and `B = {0, 2}` satisfy `0 ∈ A ∩ B` yet
`#(A + B) = 2 < #A + #B - 1` and `#(A + B) < min 4 (#A + #B - 1)`. -/
theorem not_scherk_of_nonunique_zero :
    ∃ A B : Finset (ZMod 4),
      (0 : ZMod 4) ∈ A ∧ (0 : ZMod 4) ∈ B ∧
      #(A + B) = 2 ∧ #(A + B) < #A + #B - 1 ∧ #(A + B) < min 4 (#A + #B - 1) := by
  refine ⟨{0, 2}, {0, 2}, ?_⟩
  decide

/-- Sharpness counterexample showing `0 ∈ A` is necessary in Scherk's theorem: in `ZMod 4`,
`A = {1, 3}` and `B = {0, 2}` satisfy `0 ∉ A`, `0 ∈ B`, and vacuously unique `a + b = 0` (since
no solution exists), yet `#(A + B) = 2 < #A + #B - 1` and `#(A + B) < min 4 (#A + #B - 1)`. -/
theorem not_scherk_of_zero_notMem :
    ∃ A B : Finset (ZMod 4),
      (0 : ZMod 4) ∉ A ∧ (0 : ZMod 4) ∈ B ∧
      (∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) ∧
      #(A + B) = 2 ∧ #(A + B) < #A + #B - 1 ∧ #(A + B) < min 4 (#A + #B - 1) := by
  refine ⟨{1, 3}, {0, 2}, ?_⟩
  decide

end ZMod
