module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.ConeRationality
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-!
# Birkhoff–Grothendieck Splitting Multisets and Exterior-Power Rigidity on $\mathbb{P}^1$

Finite locally free sheaves on $\mathbb{P}^1_K$ over a field $K$ correspond up to isomorphism to
finite multisets $\mu \in \mathrm{Multiset}\,\mathbb{Z}$, with rank $\lvert\mu\rvert$, degree
$\sum_{x \in \mu} x$, direct sums $\mu + \nu$, and repeated sums `Multiset.replicate r a`. Building
on `Multiset ℤ`, `AlgebraicGeometry.bendAndBreakDim`, and
`TauCeti.AlgebraicGeometry.projectiveLine`, this module develops the splitting calculus, upper-tail
dominance partial order, exterior-power Chern and Künneth identities, ampleness, twisting-sheaf
realization on $\mathbb{P}^1_K$, and exterior-power splitting rigidity.

## Main declarations

- `splittingTwist`, `splittingTensor`, `splittingExtPow`, `sum_splittingExtPow`,
  `splittingExtPow_add`, `splittingCountGe`, `splittingH0`, `SplittingInjectsInto`,
  `SplittingInjectsInto.sum_le_of_card_eq`, `SplittingInjectsInto.eq_of_card_eq_of_sum_eq`.
- `IsAmpleSplitting`, `IsSemipositiveSplitting`, `minimalTangentPosPart`,
  `minimalTangentSplitting`, `IsAmpleSplitting.sum_eq_card_add_one_iff`,
  `IsAmpleSplitting.sum_le_card_add_one_iff`,
  `IsAmpleSplitting.eq_replicate_or_eq_minimalTangentPosPart_of_splittingExtPow_injectsInto`.
- `le_and_splittingInjectsInto_minimalTangentPosPart_of_extPow`,
  `length_lt_two_of_isAmpleSplitting_list`,
  `le_and_sum_minimalTangentSplitting_le_of_bendAndBreakDim_le_one`,
  `sum_eulerDegree_twistingSheaf_projectiveLine`,
  `sum_finrank_cohomology_zero_twistingSheaf_projectiveLine`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### Part 1: Twists, Tensor Products, Exterior Powers, and Chern–Künneth Identities -/

/-- The $m$-twist $\mu(m) = \{x + m \mid x \in \mu\}$ of a splitting multiset on $\mathbb{P}^1$. -/
def splittingTwist (m : ℤ) (μ : Multiset ℤ) : Multiset ℤ := μ.map (· + m)

/-- Definitional formula for `AlgebraicGeometry.splittingTwist`. -/
theorem splittingTwist_def (m : ℤ) (μ : Multiset ℤ) : splittingTwist m μ = μ.map (· + m) := rfl

/-- Twisting preserves the rank of a splitting multiset. -/
@[simp, grind =] theorem card_splittingTwist (m : ℤ) (μ : Multiset ℤ) :
    (splittingTwist m μ).card = μ.card := Multiset.card_map _ _

/-- Twisting by $m$ shifts the degree of $\mu$ by $\mathrm{rk}(\mu) \cdot m$. -/
@[simp, grind =] theorem sum_splittingTwist (m : ℤ) (μ : Multiset ℤ) :
    (splittingTwist m μ).sum = μ.sum + (μ.card : ℤ) * m := by
  induction μ using Multiset.induction_on with
  | empty => simp [splittingTwist]
  | cons a μ ih =>
    simp only [splittingTwist, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- Membership characterization for `AlgebraicGeometry.splittingTwist`. -/
@[simp, grind =] theorem mem_splittingTwist {m x : ℤ} {μ : Multiset ℤ} :
    x ∈ splittingTwist m μ ↔ x - m ∈ μ := by
  rw [splittingTwist, Multiset.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ by simpa [← hxy] using hy, fun h ↦ ⟨x - m, h, sub_add_cancel x m⟩⟩

/-- Twisting by $0$ acts as the identity on splitting multisets. -/
@[simp, grind =] theorem splittingTwist_zero (μ : Multiset ℤ) : splittingTwist 0 μ = μ := by
  simp [splittingTwist]

/-- Iterated twists add their shift integers. -/
@[simp, grind =] theorem splittingTwist_splittingTwist (m₁ m₂ : ℤ) (μ : Multiset ℤ) :
    splittingTwist m₂ (splittingTwist m₁ μ) = splittingTwist (m₁ + m₂) μ := by
  simp [splittingTwist, add_assoc]

/-- Twisting distributes over direct sums of splitting multisets. -/
@[simp, grind =] theorem splittingTwist_add (m : ℤ) (μ ν : Multiset ℤ) :
    splittingTwist m (μ + ν) = splittingTwist m μ + splittingTwist m ν := Multiset.map_add _ _ _

/-- Twisting a repeated splitting multiset shifts its common slope by $m$. -/
@[simp, grind =] theorem splittingTwist_replicate (m : ℤ) (r : ℕ) (a : ℤ) :
    splittingTwist m (Multiset.replicate r a) = Multiset.replicate r (a + m) := by
  rw [splittingTwist_def, Multiset.map_replicate]

/-- Tensor product $\mu \otimes \nu = \{x + y \mid (x, y) \in \mu \times \nu\}$ with product
multiplicity. -/
def splittingTensor (μ ν : Multiset ℤ) : Multiset ℤ := (μ ×ˢ ν).map fun p ↦ p.1 + p.2

/-- Definitional formula for `AlgebraicGeometry.splittingTensor`. -/
theorem splittingTensor_def (μ ν : Multiset ℤ) :
    splittingTensor μ ν = (μ ×ˢ ν).map fun p ↦ p.1 + p.2 := rfl

/-- The rank of a tensor product of splitting multisets is the product of their ranks. -/
@[simp, grind =] theorem card_splittingTensor (μ ν : Multiset ℤ) :
    (splittingTensor μ ν).card = μ.card * ν.card := by
  rw [splittingTensor, Multiset.card_map, Multiset.card_product]

/-- Left annihilation of `AlgebraicGeometry.splittingTensor` by the empty splitting multiset. -/
@[simp, grind =] theorem splittingTensor_zero_left (ν : Multiset ℤ) : splittingTensor 0 ν = 0 := by
  simp [splittingTensor]

/-- Right annihilation of `AlgebraicGeometry.splittingTensor` by the empty splitting multiset. -/
@[simp, grind =] theorem splittingTensor_zero_right (μ : Multiset ℤ) : splittingTensor μ 0 = 0 := by
  simp [splittingTensor]

/-- Tensoring on the left with a singleton `{a}` coincides with `splittingTwist a`. -/
@[simp, grind =] theorem splittingTensor_singleton_left (a : ℤ) (ν : Multiset ℤ) :
    splittingTensor {a} ν = splittingTwist a ν := by
  rw [splittingTensor, splittingTwist, ← Multiset.cons_zero, Multiset.cons_product,
    Multiset.zero_product, Multiset.add_zero, Multiset.map_map]; congr 1; ext y; exact add_comm a y

/-- Left distributivity of `AlgebraicGeometry.splittingTensor` over direct sums. -/
@[simp, grind =] theorem splittingTensor_add_left (μ₁ μ₂ ν : Multiset ℤ) :
    splittingTensor (μ₁ + μ₂) ν = splittingTensor μ₁ ν + splittingTensor μ₂ ν := by
  rw [splittingTensor, Multiset.add_product, Multiset.map_add]; rfl

/-- Right distributivity of `AlgebraicGeometry.splittingTensor` over direct sums. -/
@[simp, grind =] theorem splittingTensor_add_right (μ ν₁ ν₂ : Multiset ℤ) :
    splittingTensor μ (ν₁ + ν₂) = splittingTensor μ ν₁ + splittingTensor μ ν₂ := by
  rw [splittingTensor, Multiset.product_add, Multiset.map_add]; rfl

/-- Commutativity $\mu \otimes \nu = \nu \otimes \mu$ of the splitting tensor product. -/
theorem splittingTensor_comm (μ ν : Multiset ℤ) : splittingTensor μ ν = splittingTensor ν μ := by
  rw [splittingTensor, splittingTensor, ← Multiset.map_swap_product ν μ, Multiset.map_map]
  congr 1; ext ⟨y, x⟩; exact add_comm x y

/-- Tensoring on the right with a singleton `{a}` coincides with `splittingTwist a`. -/
@[simp, grind =] theorem splittingTensor_singleton_right (μ : Multiset ℤ) (a : ℤ) :
    splittingTensor μ {a} = splittingTwist a μ :=
  (splittingTensor_comm μ {a}).trans (splittingTensor_singleton_left a μ)

/-- Tensor-product Chern degree formula $\deg(\mu \otimes \nu) = \mathrm{rk}(\nu)\deg(\mu) +
\mathrm{rk}(\mu)\deg(\nu)$. -/
@[simp, grind =] theorem sum_splittingTensor (μ ν : Multiset ℤ) :
    (splittingTensor μ ν).sum = (ν.card : ℤ) * μ.sum + (μ.card : ℤ) * ν.sum := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [← Multiset.singleton_add, splittingTensor_add_left, Multiset.sum_add,
      splittingTensor_singleton_left, sum_splittingTwist, ih, Multiset.card_add,
      Multiset.card_singleton, Multiset.sum_add, Multiset.sum_singleton]; push_cast; ring

/-- The $p$-th exterior power $\bigwedge^p \mu = \{\sum_{x \in \tau} x \mid \tau \in
\mathcal{P}_p(\mu)\}$ of a splitting multiset $\mu$. -/
def splittingExtPow (p : ℕ) (μ : Multiset ℤ) : Multiset ℤ :=
  (Multiset.powersetCard p μ).map Multiset.sum

/-- Definitional formula for `AlgebraicGeometry.splittingExtPow`. -/
theorem splittingExtPow_def (p : ℕ) (μ : Multiset ℤ) :
    splittingExtPow p μ = (Multiset.powersetCard p μ).map Multiset.sum := rfl

/-- The rank of the $p$-th exterior power is $\binom{\mathrm{rk}(\mu)}{p}$. -/
@[simp, grind =] theorem card_splittingExtPow (p : ℕ) (μ : Multiset ℤ) :
    (splittingExtPow p μ).card = μ.card.choose p := by
  rw [splittingExtPow, Multiset.card_map, Multiset.card_powersetCard]

/-- The $0$-th exterior power of any splitting multiset is the trivial line `{0}`. -/
@[simp, grind =] theorem splittingExtPow_zero (μ : Multiset ℤ) : splittingExtPow 0 μ = {0} := by
  simp [splittingExtPow, Multiset.powersetCard_zero_left]

/-- The $1$-st exterior power of any splitting multiset is itself. -/
@[simp, grind =] theorem splittingExtPow_one (μ : Multiset ℤ) : splittingExtPow 1 μ = μ := by
  simp [splittingExtPow, Multiset.powersetCard_one]
/-- Top exterior power $\bigwedge^{\mathrm{rk}(\mu)} \mu = \{\deg(\mu)\}$. -/
theorem splittingExtPow_card (μ : Multiset ℤ) : splittingExtPow μ.card μ = {μ.sum} := by
  simp [splittingExtPow, Multiset.powersetCard_self]
/-- Vanishing $\bigwedge^p \mu = \emptyset$ above the rank $\mathrm{rk}(\mu) < p$. -/
theorem splittingExtPow_of_card_lt {p : ℕ} {μ : Multiset ℤ} (h : μ.card < p) :
    splittingExtPow p μ = 0 := by simp [splittingExtPow, Multiset.powersetCard_eq_empty p h]
/-- Cons recurrence $\bigwedge^{p + 1}(a ::_m \mu) = \bigwedge^{p + 1} \mu +
(\bigwedge^p \mu)(a)$. -/
theorem splittingExtPow_cons (p : ℕ) (a : ℤ) (μ : Multiset ℤ) :
    splittingExtPow (p + 1) (a ::ₘ μ) =
      splittingExtPow (p + 1) μ + splittingTwist a (splittingExtPow p μ) := by
  simp only [splittingExtPow, splittingTwist, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.map_map]; congr 2; ext τ; simp [add_comm]
/-- Exterior power of a repeated sum $\bigwedge^p \mathrm{rep}_r(a) =
\mathrm{rep}_{\binom{r}{p}}(p a)$. -/
@[simp, grind =] theorem splittingExtPow_replicate (p r : ℕ) (a : ℤ) :
    splittingExtPow p (Multiset.replicate r a) =
      Multiset.replicate (r.choose p) ((p : ℤ) * a) := by
  rw [Multiset.eq_replicate]
  refine ⟨card_splittingExtPow p (Multiset.replicate r a) |>.trans (by simp), fun b hb ↦ ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨hτ_le, hτ_card⟩ := Multiset.mem_powersetCard.mp hτ
  obtain ⟨k, -, rfl⟩ := Multiset.le_replicate_iff.mp hτ_le
  have hk : k = p := by simpa using hτ_card
  subst hk; simp
/-- **Universal exterior-power Chern identity.** For $p \ge 1$, $\deg(\bigwedge^p \mu) =
\binom{\mathrm{rk}(\mu) - 1}{p - 1} \deg(\mu)$. -/
theorem sum_splittingExtPow {p : ℕ} (hp : 1 ≤ p) (μ : Multiset ℤ) :
    (splittingExtPow p μ).sum = ((μ.card - 1).choose (p - 1) : ℤ) * μ.sum := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp; rw [Nat.add_comm 1 q]
  induction μ using Multiset.induction_on generalizing q with
  | empty => simp [splittingExtPow, Multiset.powersetCard_zero_right]
  | cons a μ ih =>
    rw [splittingExtPow_cons, Multiset.sum_add, sum_splittingTwist, card_splittingExtPow,
      Multiset.card_cons, Multiset.sum_cons, Nat.add_sub_cancel]
    cases q with
    | zero => simp [splittingExtPow_one, splittingExtPow_zero, add_comm]
    | succ q =>
      rw [ih (q + 1) (by omega), ih q (by omega)]
      rcases eq_or_ne μ.card 0 with h0 | h0
      · rw [Multiset.card_eq_zero.mp h0]; simp
      · have hchoose : μ.card.choose (q + 1) =
            (μ.card - 1).choose (q + 1) + (μ.card - 1).choose q := by
          conv_lhs => rw [(Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm]
          rw [Nat.choose_succ_succ, add_comm]
        simp only [Nat.add_sub_cancel]; rw [hchoose]; push_cast; ring
/-- **Exterior-power Künneth decomposition.** $\bigwedge^p (\mu + \nu) = \sum_{i = 0}^{p}
\bigwedge^i \mu \otimes \bigwedge^{p - i} \nu$. -/
theorem splittingExtPow_add (p : ℕ) (μ ν : Multiset ℤ) :
    splittingExtPow p (μ + ν) =
      ∑ i ∈ Finset.range (p + 1),
        splittingTensor (splittingExtPow i μ) (splittingExtPow (p - i) ν) := by
  have htw : ∀ (m : ℤ) (ξ η : Multiset ℤ),
      splittingTensor (splittingTwist m ξ) η = splittingTwist m (splittingTensor ξ η) :=
    fun m ξ η ↦ by
      induction ξ using Multiset.induction_on with
      | empty => simp [splittingTwist]
      | cons b ξ ihξ =>
        have hs : splittingTwist m ({b} : Multiset ℤ) = {b + m} := by simp [splittingTwist]
        rw [← Multiset.singleton_add, splittingTwist_add, splittingTensor_add_left,
          splittingTensor_add_left, splittingTwist_add, ihξ, hs, splittingTensor_singleton_left,
          splittingTensor_singleton_left, splittingTwist_splittingTwist]
  induction μ using Multiset.induction_on generalizing p with
  | empty =>
    rw [Multiset.zero_add, Finset.sum_range_succ']
    simp only [Nat.sub_zero, splittingExtPow_zero, splittingTensor_singleton_left,
      splittingTwist_zero]
    rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [splittingExtPow_of_card_lt (by simp), splittingTensor_zero_left], zero_add]
  | cons a μ ih =>
    cases p with
    | zero => simp
    | succ p =>
      rw [Multiset.cons_add, splittingExtPow_cons, ih (p + 1), ih p]
      have hts : ∀ (m : ℕ) (f : ℕ → Multiset ℤ), splittingTwist a (∑ i ∈ Finset.range m, f i) =
          ∑ i ∈ Finset.range m, splittingTwist a (f i) := fun m f ↦ by
        induction m with
        | zero => simp [splittingTwist]
        | succ m ihm => rw [Finset.sum_range_succ, splittingTwist_add, ihm, Finset.sum_range_succ]
      rw [hts]; conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, splittingExtPow_zero]
      have hcongr : ∑ k ∈ Finset.range (p + 1),
          splittingTensor (splittingExtPow (k + 1) (a ::ₘ μ)) (splittingExtPow (p - k) ν) =
          ∑ k ∈ Finset.range (p + 1),
            (splittingTensor (splittingExtPow (k + 1) μ) (splittingExtPow (p - k) ν) +
              splittingTwist a
                (splittingTensor (splittingExtPow k μ) (splittingExtPow (p - k) ν))) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [splittingExtPow_cons, splittingTensor_add_left, htw]
      rw [hcongr, Finset.sum_add_distrib]; ac_rfl

/-! ### Part 2: Upper-Tail Counts, Section Counts, and the Injection Partial Order -/

/-- Upper-tail count $\mathrm{count}_{\ge t}(\mu) = \lvert\{x \in \mu \mid t \le x\}\rvert$. -/
def splittingCountGe (t : ℤ) (μ : Multiset ℤ) : ℕ := (μ.filter (t ≤ ·)).card

/-- Definitional formula for `AlgebraicGeometry.splittingCountGe`. -/
theorem splittingCountGe_def (t : ℤ) (μ : Multiset ℤ) :
    splittingCountGe t μ = (μ.filter (t ≤ ·)).card := rfl

/-- The upper-tail count of the empty splitting multiset is `0`. -/
@[simp, grind =] theorem splittingCountGe_zero (t : ℤ) : splittingCountGe t 0 = 0 := rfl

/-- Cons recurrence for `AlgebraicGeometry.splittingCountGe`. -/
@[simp, grind =] theorem splittingCountGe_cons (t a : ℤ) (μ : Multiset ℤ) :
    splittingCountGe t (a ::ₘ μ) = (if t ≤ a then 1 else 0) + splittingCountGe t μ := by
  rw [splittingCountGe, Multiset.filter_cons, Multiset.card_add]
  split_ifs <;> simp [splittingCountGe]

/-- Upper-tail count of a singleton splitting multiset `{a}`. -/
@[simp, grind =] theorem splittingCountGe_singleton (t a : ℤ) :
    splittingCountGe t {a} = if t ≤ a then 1 else 0 := by
  rw [← Multiset.cons_zero, splittingCountGe_cons, splittingCountGe_zero, add_zero]

/-- Additivity of `AlgebraicGeometry.splittingCountGe` over direct sums. -/
@[simp, grind =] theorem splittingCountGe_add (t : ℤ) (μ ν : Multiset ℤ) :
    splittingCountGe t (μ + ν) = splittingCountGe t μ + splittingCountGe t ν := by
  rw [splittingCountGe, Multiset.filter_add, Multiset.card_add]; rfl

/-- Upper-tail count of a repeated splitting multiset `Multiset.replicate r a`. -/
@[simp, grind =] theorem splittingCountGe_replicate (t : ℤ) (r : ℕ) (a : ℤ) :
    splittingCountGe t (Multiset.replicate r a) = if t ≤ a then r else 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Multiset.replicate_succ, splittingCountGe_cons, ih]; split_ifs <;> omega

/-- Twisting by $m$ shifts the threshold of `AlgebraicGeometry.splittingCountGe` by $-m$. -/
@[simp, grind =] theorem splittingCountGe_splittingTwist (t m : ℤ) (μ : Multiset ℤ) :
    splittingCountGe t (splittingTwist m μ) = splittingCountGe (t - m) μ := by
  induction μ using Multiset.induction_on with
  | empty => simp [splittingTwist]
  | cons a μ ih =>
    have hs : splittingTwist m ({a} : Multiset ℤ) = {a + m} := by simp [splittingTwist]
    rw [← Multiset.singleton_add, splittingTwist_add, splittingCountGe_add, ih,
      splittingCountGe_add, hs, ← Multiset.cons_zero, splittingCountGe_cons, splittingCountGe_zero,
      ← Multiset.cons_zero, splittingCountGe_cons, splittingCountGe_zero]; split_ifs <;> omega

/-- Antitonicity of `AlgebraicGeometry.splittingCountGe` in the threshold $t$. -/
theorem splittingCountGe_antitone {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂) (μ : Multiset ℤ) :
    splittingCountGe t₂ μ ≤ splittingCountGe t₁ μ :=
  Multiset.card_le_card (Multiset.monotone_filter_right μ fun _ hx ↦ ht.trans hx)

/-- **Multiplicity recovery.** $\mathrm{mult}_\mu(t) + \mathrm{count}_{\ge t + 1}(\mu) =
\mathrm{count}_{\ge t}(\mu)$. -/
theorem count_add_splittingCountGe_add_one (t : ℤ) (μ : Multiset ℤ) :
    Multiset.count t μ + splittingCountGe (t + 1) μ = splittingCountGe t μ := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.count_cons, splittingCountGe_cons, splittingCountGe_cons]; split_ifs <;> omega

/-- Global section count $h^0(\mu) = \sum_{x \in \mu} (x + 1)^+$ of a splitting multiset. -/
def splittingH0 (μ : Multiset ℤ) : ℕ := (μ.map fun x ↦ (x + 1).toNat).sum

/-- Definitional formula for `AlgebraicGeometry.splittingH0`. -/
theorem splittingH0_def (μ : Multiset ℤ) :
    splittingH0 μ = (μ.map fun x ↦ (x + 1).toNat).sum := rfl

/-- The empty splitting multiset has `0` global sections. -/
@[simp, grind =] theorem splittingH0_zero : splittingH0 0 = 0 := rfl

/-- Cons recurrence for `AlgebraicGeometry.splittingH0`. -/
@[simp, grind =] theorem splittingH0_cons (a : ℤ) (μ : Multiset ℤ) :
    splittingH0 (a ::ₘ μ) = (a + 1).toNat + splittingH0 μ := by simp [splittingH0]

/-- Additivity of `AlgebraicGeometry.splittingH0` over direct sums. -/
@[simp, grind =] theorem splittingH0_add (μ ν : Multiset ℤ) :
    splittingH0 (μ + ν) = splittingH0 μ + splittingH0 ν := by simp [splittingH0]

/-- Global section count of a line-bundle singleton `{a}`. -/
@[simp, grind =] theorem splittingH0_singleton (a : ℤ) : splittingH0 {a} = (a + 1).toNat := by
  simp [splittingH0]

/-- Upper-tail dominance partial order $\mu \preceq_{\mathrm{inj}} \nu$ on splitting multisets. -/
def SplittingInjectsInto (μ ν : Multiset ℤ) : Prop :=
  μ.card ≤ ν.card ∧ ∀ t : ℤ, splittingCountGe t μ ≤ splittingCountGe t ν

/-- Definitional equality unfolding `AlgebraicGeometry.SplittingInjectsInto`. -/
theorem splittingInjectsInto_def (μ ν : Multiset ℤ) :
    SplittingInjectsInto μ ν =
      (μ.card ≤ ν.card ∧ ∀ t : ℤ, splittingCountGe t μ ≤ splittingCountGe t ν) := rfl

/-- Characterization of `AlgebraicGeometry.SplittingInjectsInto` by rank and upper-tail count
inequalities. -/
@[grind =] theorem splittingInjectsInto_iff {μ ν : Multiset ℤ} :
    SplittingInjectsInto μ ν ↔
      μ.card ≤ ν.card ∧ ∀ t : ℤ, splittingCountGe t μ ≤ splittingCountGe t ν := Iff.rfl
/-- Reflexivity of `AlgebraicGeometry.SplittingInjectsInto`. -/
theorem splittingInjectsInto_refl (μ : Multiset ℤ) : SplittingInjectsInto μ μ :=
  ⟨le_rfl, fun _ ↦ le_rfl⟩
/-- Transitivity of `AlgebraicGeometry.SplittingInjectsInto`. -/
theorem SplittingInjectsInto.trans {μ ν ξ : Multiset ℤ}
    (h₁ : SplittingInjectsInto μ ν) (h₂ : SplittingInjectsInto ν ξ) : SplittingInjectsInto μ ξ :=
  ⟨h₁.1.trans h₂.1, fun t ↦ (h₁.2 t).trans (h₂.2 t)⟩
/-- Antisymmetry of `AlgebraicGeometry.SplittingInjectsInto`. -/
theorem SplittingInjectsInto.antisymm {μ ν : Multiset ℤ}
    (h₁ : SplittingInjectsInto μ ν) (h₂ : SplittingInjectsInto ν μ) : μ = ν := by
  ext t
  have := h₁.2 t; have := h₂.2 t; have := h₁.2 (t + 1); have := h₂.2 (t + 1)
  have := count_add_splittingCountGe_add_one t μ; have := count_add_splittingCountGe_add_one t ν
  omega
/-- Direct-sum monotonicity $\mu \preceq_{\mathrm{inj}} \mu + \nu$. -/
theorem splittingInjectsInto_add_right (μ ν : Multiset ℤ) : SplittingInjectsInto μ (μ + ν) :=
  ⟨by simp, fun t ↦ by simp⟩
/-- Compatibility of `AlgebraicGeometry.SplittingInjectsInto` with direct sums. -/
theorem SplittingInjectsInto.add {μ₁ ν₁ μ₂ ν₂ : Multiset ℤ}
    (h₁ : SplittingInjectsInto μ₁ ν₁) (h₂ : SplittingInjectsInto μ₂ ν₂) :
    SplittingInjectsInto (μ₁ + μ₂) (ν₁ + ν₂) :=
  ⟨by simpa using Nat.add_le_add h₁.1 h₂.1,
    fun t ↦ by simpa using Nat.add_le_add (h₁.2 t) (h₂.2 t)⟩
/-- Monotonicity $\mathrm{rep}_{r_1}(a) \preceq_{\mathrm{inj}} \mathrm{rep}_{r_2}(a)$ for
$r_1 \le r_2$. -/
theorem splittingInjectsInto_replicate_of_le {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (a : ℤ) :
    SplittingInjectsInto (Multiset.replicate r₁ a) (Multiset.replicate r₂ a) :=
  ⟨by simpa using hr, fun t ↦ by simp only [splittingCountGe_replicate]; split_ifs <;> omega⟩
/-- Twist invariance of `AlgebraicGeometry.SplittingInjectsInto`. -/
theorem SplittingInjectsInto.splittingTwist {μ ν : Multiset ℤ}
    (h : SplittingInjectsInto μ ν) (m : ℤ) :
    SplittingInjectsInto (AlgebraicGeometry.splittingTwist m μ)
      (AlgebraicGeometry.splittingTwist m ν) :=
  ⟨by simpa using h.1, fun t ↦ by simpa using h.2 (t - m)⟩
private theorem splittingH0_eq_sum_range (μ : Multiset ℤ) {M : ℕ} (hM : ∀ x ∈ μ, x < (M : ℤ)) :
    splittingH0 μ = ∑ s ∈ Finset.range M, splittingCountGe (s : ℤ) μ := by
  have hite : ∀ {z : ℤ} {K : ℕ}, z ≤ (K : ℤ) →
      z.toNat = ∑ s ∈ Finset.range K, if (s : ℤ) < z then 1 else 0 := by
    intro z K hz; induction K with
    | zero => rw [Finset.sum_range_zero, Int.toNat_of_nonpos (by simpa using hz)]
    | succ K ihK =>
      rw [Finset.sum_range_succ]
      rcases lt_or_eq_of_le hz with hlt | rfl
      · rw [ihK (by omega)]; split_ifs <;> omega
      · have hp : ∑ s ∈ Finset.range K, (if (s : ℤ) < ((K + 1 : ℕ) : ℤ) then 1 else 0) = K := by
          trans ∑ _s ∈ Finset.range K, 1
          · exact Finset.sum_congr rfl fun s hs ↦ by
              rw [Finset.mem_range] at hs; split_ifs <;> omega
          · simp
        rw [hp]; split_ifs <;> omega
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [splittingH0_cons, ih (fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)),
      hite (Int.add_one_le_of_lt (hM a (Multiset.mem_cons_self a μ))), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [splittingCountGe_cons]; split_ifs <;> omega
private theorem exists_bounds (μ : Multiset ℤ) :
    (∃ M : ℕ, ∀ x ∈ μ, x < (M : ℤ)) ∧ (∃ m₀ : ℤ, ∀ x ∈ μ, m₀ ≤ x) := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | cons a μ ih =>
    obtain ⟨⟨M, hM⟩, ⟨m₀, hm₀⟩⟩ := ih
    refine ⟨⟨max M (Int.toNat a + 1), fun x hx ↦ ?_⟩, ⟨min a m₀, fun x hx ↦ ?_⟩⟩
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · have : Int.toNat x + 1 ≤ max M (Int.toNat x + 1) := le_max_right _ _; omega
      · have := hM x hx; have : M ≤ max M (Int.toNat a + 1) := le_max_left _ _; omega
    · exact (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ min_le_left _ _)
        (fun h ↦ (min_le_right _ _).trans (hm₀ x h))

/-- Global section monotonicity: $\mu \preceq_{\mathrm{inj}} \nu \implies h^0(\mu) \le h^0(\nu)$. -/
theorem SplittingInjectsInto.splittingH0_le {μ ν : Multiset ℤ} (h : SplittingInjectsInto μ ν) :
    splittingH0 μ ≤ splittingH0 ν := by
  obtain ⟨M, hM⟩ := (exists_bounds (μ + ν)).1
  rw [splittingH0_eq_sum_range μ (fun x hx ↦ hM x (Multiset.mem_add.mpr (Or.inl hx))),
    splittingH0_eq_sum_range ν (fun x hx ↦ hM x (Multiset.mem_add.mpr (Or.inr hx)))]
  exact Finset.sum_le_sum fun s _ ↦ h.2 (s : ℤ)
private theorem sum_eq_card_mul_add_h0_twist (μ : Multiset ℤ) (m₀ : ℤ) (hm₀ : ∀ x ∈ μ, m₀ ≤ x) :
    μ.sum =
      (μ.card : ℤ) * m₀ + (splittingH0 (AlgebraicGeometry.splittingTwist (-m₀ - 1) μ) : ℤ) := by
  induction μ using Multiset.induction_on with
  | empty => simp [AlgebraicGeometry.splittingTwist]
  | cons a μ ih =>
    have ha : m₀ ≤ a := hm₀ a (Multiset.mem_cons_self a μ)
    have hcons : AlgebraicGeometry.splittingTwist (-m₀ - 1) (a ::ₘ μ) =
        (a - m₀ - 1) ::ₘ AlgebraicGeometry.splittingTwist (-m₀ - 1) μ := by
      simp [AlgebraicGeometry.splittingTwist, sub_eq_add_neg, add_assoc]
    rw [Multiset.sum_cons, Multiset.card_cons, hcons, splittingH0_cons,
      ih (fun x hx ↦ hm₀ x (Multiset.mem_cons_of_mem hx))]
    have : ((a - m₀ - 1 + 1).toNat : ℤ) = a - m₀ := by omega
    push_cast; linarith
/-- **Equal-rank degree monotonicity.** $\mu \preceq_{\mathrm{inj}} \nu$ and
$\mathrm{rk}(\mu) = \mathrm{rk}(\nu)$ imply $\deg(\mu) \le \deg(\nu)$. -/
theorem SplittingInjectsInto.sum_le_of_card_eq {μ ν : Multiset ℤ}
    (h : SplittingInjectsInto μ ν) (hcard : μ.card = ν.card) : μ.sum ≤ ν.sum := by
  obtain ⟨m₀, hm₀⟩ := (exists_bounds (μ + ν)).2
  rw [sum_eq_card_mul_add_h0_twist μ m₀ (fun x hx ↦ hm₀ x (Multiset.mem_add.mpr (Or.inl hx))),
    sum_eq_card_mul_add_h0_twist ν m₀ (fun x hx ↦ hm₀ x (Multiset.mem_add.mpr (Or.inr hx))), hcard]
  exact add_le_add_right (by exact_mod_cast (h.splittingTwist (-m₀ - 1)).splittingH0_le) _
/-- **Equal-rank degree rigidity.** $\mu \preceq_{\mathrm{inj}} \nu$, $\mathrm{rk}(\mu) =
\mathrm{rk}(\nu)$, and $\deg(\mu) = \deg(\nu)$ imply $\mu = \nu$. -/
theorem SplittingInjectsInto.eq_of_card_eq_of_sum_eq {μ ν : Multiset ℤ}
    (h : SplittingInjectsInto μ ν) (hcard : μ.card = ν.card) (hsum : μ.sum = ν.sum) : μ = ν := by
  refine h.antisymm ⟨hcard.ge, fun t ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := (exists_bounds (μ + ν)).2; let m₁ := min m₀ (t - 1)
  have hsumμ := sum_eq_card_mul_add_h0_twist μ m₁
    (fun x hx ↦ (min_le_left m₀ (t - 1)).trans (hm₀ x (Multiset.mem_add.mpr (Or.inl hx))))
  have hsumν := sum_eq_card_mul_add_h0_twist ν m₁
    (fun x hx ↦ (min_le_left m₀ (t - 1)).trans (hm₀ x (Multiset.mem_add.mpr (Or.inr hx))))
  have hh0_eq : splittingH0 (AlgebraicGeometry.splittingTwist (-m₁ - 1) μ) =
      splittingH0 (AlgebraicGeometry.splittingTwist (-m₁ - 1) ν) := by rw [hcard] at hsumμ; omega
  obtain ⟨M, hM⟩ := (exists_bounds (AlgebraicGeometry.splittingTwist (-m₁ - 1) μ +
    AlgebraicGeometry.splittingTwist (-m₁ - 1) ν)).1
  let M' := max M (Int.toNat (t - m₁) + 1)
  have hM' : ∀ x ∈ AlgebraicGeometry.splittingTwist (-m₁ - 1) μ +
      AlgebraicGeometry.splittingTwist (-m₁ - 1) ν, x < (M' : ℤ) := fun x hx ↦ by
    have := hM x hx; have : M ≤ M' := le_max_left _ _; omega
  rw [splittingH0_eq_sum_range _ (fun x hx ↦ hM' x (Multiset.mem_add.mpr (Or.inl hx))),
    splittingH0_eq_sum_range _ (fun x hx ↦ hM' x (Multiset.mem_add.mpr (Or.inr hx)))] at hh0_eq
  have ht_le : m₁ ≤ t - 1 := min_le_right _ _
  have hs₀ : Int.toNat (t - m₁ - 1) ∈ Finset.range M' := by
    rw [Finset.mem_range]; have : Int.toNat (t - m₁) + 1 ≤ M' := le_max_right _ _; omega
  have hall_le : ∀ s ∈ Finset.range M',
      splittingCountGe s (AlgebraicGeometry.splittingTwist (-m₁ - 1) μ) ≤
        splittingCountGe s (AlgebraicGeometry.splittingTwist (-m₁ - 1) ν) :=
    fun s _ ↦ by simp only [splittingCountGe_splittingTwist]; exact h.2 _
  simpa only [splittingCountGe_splittingTwist,
    (by omega : (Int.toNat (t - m₁ - 1) : ℤ) - (-m₁ - 1) = t)] using
    ((Finset.sum_eq_sum_iff_of_le hall_le).mp hh0_eq _ hs₀).ge

/-! ### Part 3: Ampleness, Semipositivity, and Minimal Rational Tangent Splittings -/

/-- A splitting multiset $\mu$ is **ample** when every $x \in \mu$ satisfies $1 \le x$. -/
def IsAmpleSplitting (μ : Multiset ℤ) : Prop := ∀ x ∈ μ, 1 ≤ x

/-- Definitional equality unfolding `AlgebraicGeometry.IsAmpleSplitting`. -/
theorem isAmpleSplitting_def (μ : Multiset ℤ) : IsAmpleSplitting μ = (∀ x ∈ μ, 1 ≤ x) := rfl

/-- Elementwise characterization of `AlgebraicGeometry.IsAmpleSplitting`. -/
@[grind =] theorem isAmpleSplitting_iff {μ : Multiset ℤ} :
    IsAmpleSplitting μ ↔ ∀ x ∈ μ, 1 ≤ x := Iff.rfl

/-- A splitting multiset $\mu$ is **semipositive** when every $x \in \mu$ satisfies $0 \le x$. -/
def IsSemipositiveSplitting (μ : Multiset ℤ) : Prop := ∀ x ∈ μ, 0 ≤ x

/-- Definitional equality unfolding `AlgebraicGeometry.IsSemipositiveSplitting`. -/
theorem isSemipositiveSplitting_def (μ : Multiset ℤ) :
    IsSemipositiveSplitting μ = (∀ x ∈ μ, 0 ≤ x) := rfl

/-- Elementwise characterization of `AlgebraicGeometry.IsSemipositiveSplitting`. -/
@[grind =] theorem isSemipositiveSplitting_iff {μ : Multiset ℤ} :
    IsSemipositiveSplitting μ ↔ ∀ x ∈ μ, 0 ≤ x := Iff.rfl

/-- Every ample splitting multiset is semipositive. -/
theorem IsAmpleSplitting.isSemipositiveSplitting {μ : Multiset ℤ} (h : IsAmpleSplitting μ) :
    IsSemipositiveSplitting μ := fun x hx ↦ by have := h x hx; omega

/-- Ampleness is equivalent to $\mathrm{count}_{\ge 1}(\mu) = \mathrm{rk}(\mu)$. -/
theorem isAmpleSplitting_iff_splittingCountGe_one {μ : Multiset ℤ} :
    IsAmpleSplitting μ ↔ splittingCountGe 1 μ = μ.card := by
  rw [isAmpleSplitting_iff, splittingCountGe]
  refine ⟨fun h ↦ by rw [Multiset.filter_eq_self.mpr h], fun h x hx ↦ ?_⟩
  have heq : μ.filter (1 ≤ ·) = μ := Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) h.ge
  exact (Multiset.mem_filter.mp (heq.symm ▸ hx)).2

/-- Ampleness is equivalent to $\mathrm{rep}_{\mathrm{rk}(\mu)}(1) \preceq_{\mathrm{inj}} \mu$. -/
theorem isAmpleSplitting_iff_replicate_splittingInjectsInto {μ : Multiset ℤ} :
    IsAmpleSplitting μ ↔ SplittingInjectsInto (Multiset.replicate μ.card 1) μ := by
  rw [isAmpleSplitting_iff_splittingCountGe_one, splittingInjectsInto_iff]
  refine ⟨fun h ↦ ⟨by simp, fun t ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [splittingCountGe_replicate]; split_ifs with ht
    · exact h ▸ splittingCountGe_antitone ht μ
    · exact Nat.zero_le _
  · have h1 := h.2 1; simp only [splittingCountGe_replicate, le_refl, ↓reduceIte] at h1
    exact le_antisymm (Multiset.card_le_card (Multiset.filter_le _ _)) h1

/-- The empty splitting multiset is ample. -/
@[simp] theorem isAmpleSplitting_zero :
    IsAmpleSplitting 0 := by simp [IsAmpleSplitting]

/-- A singleton splitting multiset `{a}` is ample if and only if $1 \le a$. -/
@[simp, grind =] theorem isAmpleSplitting_singleton_iff {a : ℤ} :
    IsAmpleSplitting {a} ↔ 1 ≤ a := by simp [IsAmpleSplitting]

/-- A direct sum $\mu + \nu$ is ample if and only if both $\mu$ and $\nu$ are ample. -/
@[simp, grind =] theorem isAmpleSplitting_add_iff {μ ν : Multiset ℤ} :
    IsAmpleSplitting (μ + ν) ↔ IsAmpleSplitting μ ∧ IsAmpleSplitting ν := by
  simp only [isAmpleSplitting_iff, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

/-- A repeated splitting multiset $\mathrm{rep}_r(a)$ is ample if and only if $r = 0$ or
$1 \le a$. -/
@[grind =] theorem isAmpleSplitting_replicate_iff {r : ℕ} {a : ℤ} :
    IsAmpleSplitting (Multiset.replicate r a) ↔ r = 0 ∨ 1 ≤ a := by
  simp only [isAmpleSplitting_iff, Multiset.mem_replicate, and_imp]
  rcases eq_or_ne r 0 with rfl | hr <;> simp [*]

/-- Exterior powers of positive degree preserve ampleness of splitting multisets. -/
theorem IsAmpleSplitting.splittingExtPow {μ : Multiset ℤ} (hμ : IsAmpleSplitting μ)
    {p : ℕ} (hp : 1 ≤ p) : IsAmpleSplitting (AlgebraicGeometry.splittingExtPow p μ) := by
  intro s hs; obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hs
  obtain ⟨hτ_le, hτ_card⟩ := Multiset.mem_powersetCard.mp hτ
  have hle : (τ.card : ℤ) ≤ τ.sum := by
    simpa using Multiset.card_nsmul_le_sum (a := (1 : ℤ))
      (fun x hx ↦ hμ x (Multiset.mem_of_le hτ_le hx))
  rw [hτ_card] at hle; omega

/-- The empty splitting multiset is semipositive. -/
@[simp] theorem isSemipositiveSplitting_zero :
    IsSemipositiveSplitting 0 := by simp [IsSemipositiveSplitting]

/-- A singleton splitting multiset `{a}` is semipositive if and only if $0 \le a$. -/
@[simp, grind =] theorem isSemipositiveSplitting_singleton_iff {a : ℤ} :
    IsSemipositiveSplitting {a} ↔ 0 ≤ a := by simp [IsSemipositiveSplitting]

/-- A direct sum $\mu + \nu$ is semipositive if and only if both $\mu$ and $\nu$ are
semipositive. -/
@[simp, grind =] theorem isSemipositiveSplitting_add_iff {μ ν : Multiset ℤ} :
    IsSemipositiveSplitting (μ + ν) ↔
      IsSemipositiveSplitting μ ∧ IsSemipositiveSplitting ν := by
  simp only [isSemipositiveSplitting_iff, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

/-- A repeated splitting multiset $\mathrm{rep}_r(a)$ is semipositive if and only if $r = 0$ or
$0 \le a$. -/
@[grind =] theorem isSemipositiveSplitting_replicate_iff {r : ℕ} {a : ℤ} :
    IsSemipositiveSplitting (Multiset.replicate r a) ↔ r = 0 ∨ 0 ≤ a := by
  simp only [isSemipositiveSplitting_iff, Multiset.mem_replicate, and_imp]
  rcases eq_or_ne r 0 with rfl | hr <;> simp [*]

/-- Exterior powers of any degree $p \in \mathbb{N}$ preserve semipositivity of splitting
multisets. -/
theorem IsSemipositiveSplitting.splittingExtPow {μ : Multiset ℤ}
    (hμ : IsSemipositiveSplitting μ) (p : ℕ) :
    IsSemipositiveSplitting (AlgebraicGeometry.splittingExtPow p μ) := by
  intro s hs; obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hs
  obtain ⟨hτ_le, -⟩ := Multiset.mem_powersetCard.mp hτ
  simpa using Multiset.card_nsmul_le_sum (a := (0 : ℤ))
    (fun x hx ↦ hμ x (Multiset.mem_of_le hτ_le hx))

/-- Every ample splitting multiset satisfies $\mathrm{rk}(\mu) \le \deg(\mu)$. -/
theorem IsAmpleSplitting.card_le_sum {μ : Multiset ℤ} (hμ : IsAmpleSplitting μ) :
    (μ.card : ℤ) ≤ μ.sum := by
  simpa using (isAmpleSplitting_iff_replicate_splittingInjectsInto.mp hμ).sum_le_of_card_eq
    (by simp)

/-- Minimal-degree characterization $\deg(\mu) = \mathrm{rk}(\mu) \iff \mu =
\mathrm{rep}_{\mathrm{rk}(\mu)}(1)$ for ample $\mu$. -/
theorem IsAmpleSplitting.sum_eq_card_iff {μ : Multiset ℤ} (hμ : IsAmpleSplitting μ) :
    μ.sum = (μ.card : ℤ) ↔ μ = Multiset.replicate μ.card 1 :=
  ⟨fun hsum ↦ ((isAmpleSplitting_iff_replicate_splittingInjectsInto.mp hμ).eq_of_card_eq_of_sum_eq
    (by simp) (by simpa using hsum.symm)).symm, fun h ↦ by conv_lhs => rw [h]; simp⟩

/-- Minimal tangent positive part $\tau^{+}_d = \{2\} + \mathrm{rep}_d(1)$ of VMRT dimension $d$. -/
def minimalTangentPosPart (d : ℕ) : Multiset ℤ := {2} + Multiset.replicate d 1

/-- Definitional formula for `AlgebraicGeometry.minimalTangentPosPart`. -/
theorem minimalTangentPosPart_def (d : ℕ) :
    minimalTangentPosPart d = {2} + Multiset.replicate d 1 := rfl

/-- The minimal tangent positive part $\tau^{+}_d$ has rank $d + 1$. -/
@[simp, grind =] theorem card_minimalTangentPosPart (d : ℕ) :
    (minimalTangentPosPart d).card = d + 1 := by
  rw [minimalTangentPosPart, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
    add_comm]

/-- The minimal tangent positive part $\tau^{+}_d$ has degree $d + 2$. -/
@[simp, grind =] theorem sum_minimalTangentPosPart (d : ℕ) :
    (minimalTangentPosPart d).sum = (d : ℤ) + 2 := by
  rw [minimalTangentPosPart, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate]
  simp [add_comm]

/-- The upper-tail count $\mathrm{count}_{\ge 1}(\tau^{+}_d)$ equals $d + 1$. -/
@[simp, grind =] theorem splittingCountGe_one_minimalTangentPosPart (d : ℕ) :
    splittingCountGe 1 (minimalTangentPosPart d) = d + 1 := by
  rw [minimalTangentPosPart, splittingCountGe_add, ← Multiset.cons_zero, splittingCountGe_cons,
    splittingCountGe_zero, splittingCountGe_replicate]; simp [add_comm]

/-- The upper-tail count $\mathrm{count}_{\ge 2}(\tau^{+}_d)$ equals `1`. -/
@[simp, grind =] theorem splittingCountGe_two_minimalTangentPosPart (d : ℕ) :
    splittingCountGe 2 (minimalTangentPosPart d) = 1 := by
  rw [minimalTangentPosPart, splittingCountGe_add, ← Multiset.cons_zero, splittingCountGe_cons,
    splittingCountGe_zero, splittingCountGe_replicate]; simp

/-- Vanishing $\mathrm{count}_{\ge t}(\tau^{+}_d) = 0$ for $t \ge 3$. -/
theorem splittingCountGe_of_three_le_minimalTangentPosPart {t : ℤ} (ht : 3 ≤ t) (d : ℕ) :
    splittingCountGe t (minimalTangentPosPart d) = 0 := by
  rw [minimalTangentPosPart, splittingCountGe_add, ← Multiset.cons_zero, splittingCountGe_cons,
    splittingCountGe_zero, splittingCountGe_replicate]; split_ifs <;> omega

/-- Every minimal tangent positive part $\tau^{+}_d$ is ample. -/
theorem isAmpleSplitting_minimalTangentPosPart (d : ℕ) :
    IsAmpleSplitting (minimalTangentPosPart d) := by
  rw [minimalTangentPosPart, isAmpleSplitting_add_iff, isAmpleSplitting_singleton_iff,
    isAmpleSplitting_replicate_iff]; exact ⟨by omega, Or.inr le_rfl⟩

/-- The rational tangent line $\{2\}$ splitting-injects into $\tau^{+}_d$. -/
theorem singleton_two_splittingInjectsInto_minimalTangentPosPart (d : ℕ) :
    SplittingInjectsInto {2} (minimalTangentPosPart d) :=
  splittingInjectsInto_add_right {2} (Multiset.replicate d 1)

/-- Monotonicity $\tau^{+}_{d_1} \preceq_{\mathrm{inj}} \tau^{+}_{d_2}$ for $d_1 \le d_2$. -/
theorem minimalTangentPosPart_splittingInjectsInto_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    SplittingInjectsInto (minimalTangentPosPart d₁) (minimalTangentPosPart d₂) :=
  (splittingInjectsInto_refl {2}).add (splittingInjectsInto_replicate_of_le hd 1)

/-- Minimal rational tangent splitting $\tau_{n, d} = \{2\} + \mathrm{rep}_d(1) +
\mathrm{rep}_{n - 1 - d}(0)$. -/
def minimalTangentSplitting (n d : ℕ) : Multiset ℤ :=
  {2} + Multiset.replicate d 1 + Multiset.replicate (n - 1 - d) 0

/-- Definitional formula for `AlgebraicGeometry.minimalTangentSplitting`. -/
theorem minimalTangentSplitting_def (n d : ℕ) :
    minimalTangentSplitting n d =
      {2} + Multiset.replicate d 1 + Multiset.replicate (n - 1 - d) 0 := rfl

/-- When $d + 1 \le n$, $\tau_{n, d}$ has rank $n$. -/
theorem card_minimalTangentSplitting {n d : ℕ} (hnd : d + 1 ≤ n) :
    (minimalTangentSplitting n d).card = n := by
  rw [minimalTangentSplitting, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
    Multiset.card_replicate, Multiset.card_replicate]; omega

/-- The minimal rational tangent splitting $\tau_{n, d}$ has degree $d + 2$. -/
@[simp, grind =] theorem sum_minimalTangentSplitting (n d : ℕ) :
    (minimalTangentSplitting n d).sum = (d : ℤ) + 2 := by
  rw [minimalTangentSplitting, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton,
    Multiset.sum_replicate, Multiset.sum_replicate]; simp [add_comm]
/-- Every minimal rational tangent splitting $\tau_{n, d}$ is semipositive. -/
theorem isSemipositiveSplitting_minimalTangentSplitting (n d : ℕ) :
    IsSemipositiveSplitting (minimalTangentSplitting n d) := by
  intro x hx; rw [minimalTangentSplitting, Multiset.mem_add, Multiset.mem_add] at hx
  rcases hx with (hx | hx) | hx
  · rw [Multiset.mem_singleton.mp hx]; omega
  · rw [Multiset.eq_of_mem_replicate hx]; omega
  · rw [Multiset.eq_of_mem_replicate hx]
/-- When $n \le d + 1$, the trivial summands vanish and $\tau_{n, d} = \tau^{+}_d$. -/
theorem minimalTangentSplitting_eq_minimalTangentPosPart {n d : ℕ} (h : n ≤ d + 1) :
    minimalTangentSplitting n d = minimalTangentPosPart d := by
  rw [minimalTangentSplitting, minimalTangentPosPart, (by omega : n - 1 - d = 0),
    Multiset.replicate_zero, add_zero]
/-- $\tau_{n, d}$ is ample if and only if $n \le d + 1$. -/
@[simp, grind =] theorem isAmpleSplitting_minimalTangentSplitting_iff {n d : ℕ} :
    IsAmpleSplitting (minimalTangentSplitting n d) ↔ n ≤ d + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ minimalTangentSplitting_eq_minimalTangentPosPart h ▸
    isAmpleSplitting_minimalTangentPosPart d⟩
  by_contra hlt
  have := h 0 (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))); omega
/-- The positive part $\tau^{+}_d$ splitting-injects into $\tau_{n, d}$. -/
theorem splittingInjectsInto_minimalTangentPosPart_minimalTangentSplitting (n d : ℕ) :
    SplittingInjectsInto (minimalTangentPosPart d) (minimalTangentSplitting n d) :=
  splittingInjectsInto_add_right (minimalTangentPosPart d) (Multiset.replicate (n - 1 - d) 0)

/-! ### Part 4: Exterior-Power Splitting Dichotomy, Positive-Part Injection, and Bend-and-Break -/
/-- **Degree-$(r + 1)$ ample splitting characterization.** For ample $\mu$ of rank $r$,
$\deg(\mu) = r + 1 \iff 1 \le r \land \mu = \tau^{+}_{r - 1}$. -/
theorem IsAmpleSplitting.sum_eq_card_add_one_iff {μ : Multiset ℤ} (hμ : IsAmpleSplitting μ) :
    μ.sum = (μ.card : ℤ) + 1 ↔ 1 ≤ μ.card ∧ μ = minimalTangentPosPart (μ.card - 1) := by
  refine ⟨fun hsum ↦ ?_, fun ⟨hr, h⟩ ↦ by
    (conv_lhs => rw [h]); rw [sum_minimalTangentPosPart]; omega⟩
  induction μ using Multiset.induction_on with
  | empty => simp at hsum
  | cons a μ ih =>
    have ha : 1 ≤ a := hμ a (Multiset.mem_cons_self a μ)
    have hμ' : IsAmpleSplitting μ := fun x hx ↦ hμ x (Multiset.mem_cons_of_mem hx)
    have hle' : (μ.card : ℤ) ≤ μ.sum := hμ'.card_le_sum
    rw [Multiset.sum_cons, Multiset.card_cons] at hsum; push_cast at hsum
    refine ⟨by simp, ?_⟩; simp only [Multiset.card_cons, Nat.add_sub_cancel]
    rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
    · obtain ⟨hr', hμ_eq⟩ := ih hμ' (by omega)
      have hrep : Multiset.replicate μ.card (1 : ℤ) = 1 ::ₘ Multiset.replicate (μ.card - 1) 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hr', Multiset.replicate_succ]
      conv_lhs => rw [hμ_eq]
      rw [minimalTangentPosPart, minimalTangentPosPart, hrep, ← Multiset.singleton_add,
        ← Multiset.singleton_add, add_left_comm]
    · have hμ_eq : μ = Multiset.replicate μ.card 1 := hμ'.sum_eq_card_iff.mp (by omega)
      (conv_lhs => rw [hμ_eq]); rw [minimalTangentPosPart, ← Multiset.singleton_add]
/-- **Degree-$\le (r + 1)$ ample splitting dichotomy.** For ample $\mu$ of rank $r$,
$\deg(\mu) \le r + 1 \iff \mu = \mathrm{rep}_r(1) \lor (1 \le r \land \mu = \tau^{+}_{r - 1})$. -/
theorem IsAmpleSplitting.sum_le_card_add_one_iff {μ : Multiset ℤ} (hμ : IsAmpleSplitting μ) :
    μ.sum ≤ (μ.card : ℤ) + 1 ↔
      μ = Multiset.replicate μ.card 1 ∨
        (1 ≤ μ.card ∧ μ = minimalTangentPosPart (μ.card - 1)) := by
  have hge := hμ.card_le_sum
  refine ⟨fun hle ↦ (by omega : μ.sum = (μ.card : ℤ) ∨ μ.sum = (μ.card : ℤ) + 1).imp
    hμ.sum_eq_card_iff.mp hμ.sum_eq_card_add_one_iff.mp, fun h ↦ ?_⟩
  rcases h with h0 | h1
  · have := hμ.sum_eq_card_iff.mpr h0; omega
  · have := hμ.sum_eq_card_add_one_iff.mpr h1; omega
private theorem sum_le_card_add_splittingCountGe_two {τ : Multiset ℤ} (h2 : ∀ x ∈ τ, x ≤ 2) :
    τ.sum ≤ (τ.card : ℤ) + (splittingCountGe 2 τ : ℤ) := by
  induction τ using Multiset.induction_on with
  | empty => simp
  | cons x τ' ih =>
    have hx2 := h2 x (Multiset.mem_cons_self x τ')
    have hτ' := ih (fun y hy ↦ h2 y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.sum_cons, Multiset.card_cons, splittingCountGe_cons]
    split_ifs <;> push_cast <;> omega
private theorem splittingCountGe_extPow_minimalTangentSplitting_eq_zero (p n d : ℕ) :
    splittingCountGe ((p : ℤ) + 2) (splittingExtPow p (minimalTangentSplitting n d)) = 0 := by
  rw [splittingCountGe, Multiset.card_eq_zero, Multiset.filter_eq_nil]; intro s hs
  obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hs
  obtain ⟨hτ_le, hτ_card⟩ := Multiset.mem_powersetCard.mp hτ
  have hc2 : splittingCountGe 2 τ ≤ 1 :=
    (Multiset.card_le_card (Multiset.filter_le_filter _ hτ_le)).trans (by
      simpa only [← splittingCountGe_def, minimalTangentSplitting, splittingCountGe_add,
        splittingCountGe_replicate, show ¬((2 : ℤ) ≤ 0) by decide, ↓reduceIte, add_zero,
        ← minimalTangentPosPart_def, splittingCountGe_two_minimalTangentPosPart] using le_rfl)
  have hmem_le : ∀ x ∈ τ, x ≤ 2 := fun x hx ↦ by
    have hx' := Multiset.mem_of_le hτ_le hx
    rw [minimalTangentSplitting, Multiset.mem_add, Multiset.mem_add] at hx'
    rcases hx' with (hx' | hx') | hx'
    · rw [Multiset.mem_singleton.mp hx']
    · rw [Multiset.eq_of_mem_replicate hx']; omega
    · rw [Multiset.eq_of_mem_replicate hx']; omega
  have hsum_le := sum_le_card_add_splittingCountGe_two hmem_le; rw [hτ_card] at hsum_le; omega
/-- **Exterior-power splitting dichotomy into minimal tangent splittings.** If $\mu$ is ample of
rank $r$, $1 \le p \le r$, and $\bigwedge^p \mu \preceq_{\mathrm{inj}} \bigwedge^p \tau_{n, d}$,
then $\deg(\mu) \le r + 1$ and either $\mu = \mathrm{rep}_r(1)$ or $\mu = \tau^{+}_{r - 1}$. -/
theorem IsAmpleSplitting.eq_replicate_or_eq_minimalTangentPosPart_of_splittingExtPow_injectsInto
    {μ : Multiset ℤ} (hμ : IsAmpleSplitting μ) {p n d : ℕ} (hp : 1 ≤ p) (hpr : p ≤ μ.card)
    (hinj : SplittingInjectsInto (AlgebraicGeometry.splittingExtPow p μ)
      (AlgebraicGeometry.splittingExtPow p (minimalTangentSplitting n d))) :
    μ.sum ≤ (μ.card : ℤ) + 1 ∧
      (μ = Multiset.replicate μ.card 1 ∨ μ = minimalTangentPosPart (μ.card - 1)) := by
  have hall_le : ∀ τ ∈ Multiset.powersetCard p μ, τ.sum ≤ (p : ℤ) + 1 := fun τ hτ ↦ by
    have hle := hinj.2 ((p : ℤ) + 2)
    rw [splittingCountGe_extPow_minimalTangentSplitting_eq_zero p n d] at hle
    have := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)) τ.sum
      (Multiset.mem_map.mpr ⟨τ, hτ, rfl⟩); omega
  have hex_sub : ∀ (ν : Multiset ℤ) (k : ℕ), k ≤ ν.card → (∀ x ∈ ν, 1 ≤ x) →
      ∃ σ ≤ ν, σ.card = k ∧ (k : ℤ) ≤ σ.sum := fun ν k hk hν ↦ by
    obtain ⟨σ, hσ⟩ := Multiset.exists_mem_of_ne_zero (by
      rw [← Multiset.card_pos, Multiset.card_powersetCard]; exact Nat.choose_pos hk
      : Multiset.powersetCard k ν ≠ 0)
    obtain ⟨hσ_le, hσ_card⟩ := Multiset.mem_powersetCard.mp hσ
    exact ⟨σ, hσ_le, hσ_card, hσ_card ▸ (IsAmpleSplitting.card_le_sum fun x hx ↦
      hν x (Multiset.mem_of_le hσ_le hx))⟩
  have hno_three : ∀ a ∈ μ, a ≤ 2 := fun a ha ↦ by
    by_contra ha3; obtain ⟨μ', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨σ, hσ_le, hσ_card, hσ_ge⟩ := hex_sub μ' (p - 1) (by simp at hpr; omega)
      (fun x hx ↦ hμ x (Multiset.mem_cons_of_mem hx))
    have hsum_τ := hall_le (a ::ₘ σ)
      (Multiset.mem_powersetCard.mpr ⟨Multiset.cons_le_cons a hσ_le, by simp [hσ_card]; omega⟩)
    rw [Multiset.sum_cons] at hsum_τ; omega
  have hcount2_le : splittingCountGe 2 μ ≤ 1 := by
    rcases eq_or_lt_of_le hp with rfl | hp2
    · simpa only [splittingExtPow_one, minimalTangentSplitting, splittingCountGe_add,
        splittingCountGe_replicate, show ¬((2 : ℤ) ≤ 0) by decide, ↓reduceIte, add_zero,
        ← minimalTangentPosPart_def, splittingCountGe_two_minimalTangentPosPart] using hinj.2 2
    · by_contra hc2
      have hpos2 : 0 < (μ.filter (2 ≤ ·)).card := by rw [splittingCountGe] at hc2; omega
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos2)
      obtain ⟨μ₁, hμ₁_eq⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_mem_filter ha)
      have ha2 : 2 ≤ a := Multiset.of_mem_filter ha
      have hc1 : 0 < (μ₁.filter (2 ≤ ·)).card := by
        have hsp : splittingCountGe 2 μ = 1 + splittingCountGe 2 μ₁ := by
          rw [hμ₁_eq, splittingCountGe_cons]; split_ifs; omega
        rw [← splittingCountGe_def]; omega
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc1)
      obtain ⟨μ₂, hμ₂_eq⟩ := Multiset.exists_cons_of_mem (Multiset.mem_of_mem_filter hb)
      have hb2 : 2 ≤ b := Multiset.of_mem_filter hb
      have hμ_decomp : μ = a ::ₘ b ::ₘ μ₂ := hμ₁_eq.trans (congrArg (a ::ₘ ·) hμ₂_eq)
      obtain ⟨σ, hσ_le, hσ_card, hσ_ge⟩ := hex_sub μ₂ (p - 2)
        (by rw [hμ_decomp, Multiset.card_cons, Multiset.card_cons] at hpr; omega)
        (fun x hx ↦ hμ x (hμ_decomp ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
      have hsum_τ := hall_le (a ::ₘ b ::ₘ σ) (by
        rw [hμ_decomp, Multiset.mem_powersetCard]
        exact ⟨Multiset.cons_le_cons a (Multiset.cons_le_cons b hσ_le), by simp [hσ_card]; omega⟩)
      rw [Multiset.sum_cons, Multiset.sum_cons] at hsum_τ; omega
  have hsum_le : μ.sum ≤ (μ.card : ℤ) + 1 :=
    (sum_le_card_add_splittingCountGe_two hno_three).trans (by omega)
  exact ⟨hsum_le, (hμ.sum_le_card_add_one_iff.mp hsum_le).imp id And.right⟩
private theorem splittingCountGe_p_add_one_extPow_minimalTangentSplitting {p n d : ℕ} (hp : 1 ≤ p) :
    splittingCountGe ((p : ℤ) + 1) (splittingExtPow p (minimalTangentSplitting n d)) =
      d.choose (p - 1) ∧
    splittingCountGe ((p : ℤ) + 1) (splittingExtPow p (minimalTangentPosPart d)) =
      d.choose (p - 1) := by
  have hpos : splittingCountGe ((p : ℤ) + 1) (splittingExtPow p (minimalTangentPosPart d)) =
      d.choose (p - 1) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_comm 1 q, Nat.add_sub_cancel, minimalTangentPosPart, Multiset.singleton_add,
      splittingExtPow_cons, splittingCountGe_add, splittingCountGe_splittingTwist,
      splittingExtPow_replicate, splittingExtPow_replicate, splittingCountGe_replicate,
      splittingCountGe_replicate]; split_ifs <;> push_cast at * <;> omega
  refine ⟨?_, hpos⟩
  rw [minimalTangentSplitting, ← minimalTangentPosPart_def, splittingExtPow_add]
  have hsum : ∀ (m : ℕ) (f : ℕ → Multiset ℤ),
      splittingCountGe ((p : ℤ) + 1) (∑ i ∈ Finset.range m, f i) =
        ∑ i ∈ Finset.range m, splittingCountGe ((p : ℤ) + 1) (f i) := fun m f ↦ by
    induction m with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, splittingCountGe_add, ihm, Finset.sum_range_succ]
  rw [hsum, Finset.sum_range_succ, Nat.sub_self, splittingExtPow_zero, splittingTensor_comm,
    splittingTensor_singleton_left, splittingTwist_zero, hpos]
  suffices hrest : ∑ i ∈ Finset.range p, splittingCountGe ((p : ℤ) + 1)
      (splittingTensor (splittingExtPow i (minimalTangentPosPart d))
        (splittingExtPow (p - i) (Multiset.replicate (n - 1 - d) 0))) = 0 by rw [hrest, zero_add]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [splittingExtPow_replicate]; simp only [mul_zero]
  rw [splittingCountGe, Multiset.card_eq_zero, Multiset.filter_eq_nil]; intro s hs
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Multiset.mem_map.mp hs; rw [Multiset.mem_product] at huv
  rw [Multiset.eq_of_mem_replicate huv.2, add_zero]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [splittingExtPow_zero, Multiset.mem_singleton] at huv; rcases huv with ⟨rfl, -⟩; omega
  · have hzero_i : splittingCountGe ((i : ℤ) + 2) (splittingExtPow i (minimalTangentPosPart d)) =
        0 := by
      simpa [minimalTangentSplitting_eq_minimalTangentPosPart (Nat.zero_le (d + 1))] using
        splittingCountGe_extPow_minimalTangentSplitting_eq_zero i 0 d
    have := Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp hzero_i) u huv.1; omega
/-- **Positive-part VMRT dimension bound and injection.** If $1 \le r$, $1 \le p \le r$, and
$\bigwedge^p \tau^{+}_{r - 1} \preceq_{\mathrm{inj}} \bigwedge^p \tau_{n, d}$, then $r - 1 \le d$
and $\tau^{+}_{r - 1} \preceq_{\mathrm{inj}} \tau^{+}_d$. -/
theorem le_and_splittingInjectsInto_minimalTangentPosPart_of_extPow {r p n d : ℕ}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (hpr : p ≤ r)
    (hinj : SplittingInjectsInto (splittingExtPow p (minimalTangentPosPart (r - 1)))
      (splittingExtPow p (minimalTangentSplitting n d))) :
    r - 1 ≤ d ∧ SplittingInjectsInto (minimalTangentPosPart (r - 1)) (minimalTangentPosPart d) := by
  have hrd : r - 1 ≤ d := by
    rcases eq_or_lt_of_le hp with rfl | hp2
    · have h1 := hinj.2 1
      simp only [splittingExtPow_one, splittingCountGe_one_minimalTangentPosPart,
        minimalTangentSplitting, splittingCountGe_add, splittingCountGe_replicate,
        show ¬((1 : ℤ) ≤ 0) by decide, ↓reduceIte, add_zero, ← minimalTangentPosPart_def] at h1
      omega
    · have hle := hinj.2 ((p : ℤ) + 1)
      rw [(splittingCountGe_p_add_one_extPow_minimalTangentSplitting (n := 0) hp).2,
        (splittingCountGe_p_add_one_extPow_minimalTangentSplitting hp).1] at hle
      have hchoose_pos : 0 < d.choose (p - 1) := lt_of_lt_of_le (Nat.choose_pos (by omega)) hle
      by_contra hgt
      have hd_ge : p - 1 ≤ d := by
        by_contra hd_lt; have := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hd_lt); omega
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ p - 1)
      have hmono : ∀ t : ℕ, d.choose (k' + 1) < (d + 1 + t).choose (k' + 1) := fun t ↦ by
        induction t with
        | zero =>
          rw [add_zero, Nat.choose_succ_succ]
          exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
        | succ t iht =>
          exact lt_trans iht (by
            rw [show d + 1 + (t + 1) = (d + 1 + t) + 1 by omega, Nat.choose_succ_succ]
            exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (by omega : d < r - 1))
      have hlt := hmono t; rw [← ht, Nat.add_comm k' 1, ← hk'] at hlt; omega
  exact ⟨hrd, minimalTangentPosPart_splittingInjectsInto_mono hrd⟩
/-- **Boundary degeneration irreducibility.** Any list $L$ of ample splitting multisets of common
rank $r \ge 1$ satisfying $\sum_{\mu \in L} \deg(\mu) \le r + 1$ and ($2 \le r$ or
$\sum_{\mu \in L} \deg(\mu) \le r$) has length $\lvert L \rvert < 2$. -/
theorem length_lt_two_of_isAmpleSplitting_list {L : List (Multiset ℤ)} {r : ℕ}
    (hr : 1 ≤ r) (hamp : ∀ μ ∈ L, IsAmpleSplitting μ) (hcard : ∀ μ ∈ L, μ.card = r)
    (hdeg : (L.map Multiset.sum).sum ≤ (r : ℤ) + 1)
    (hstrong : 2 ≤ r ∨ (L.map Multiset.sum).sum ≤ (r : ℤ)) : L.length < 2 := by
  have hsum_ge : ∀ (M : List (Multiset ℤ)), (∀ μ ∈ M, IsAmpleSplitting μ) →
      (∀ μ ∈ M, μ.card = r) → (M.length : ℤ) * (r : ℤ) ≤ (M.map Multiset.sum).sum :=
    fun M hA hC ↦ by
      induction M with
      | nil => simp
      | cons μ M' ih =>
        have hμ_ge : (r : ℤ) ≤ μ.sum :=
          hC μ List.mem_cons_self ▸ (hA μ List.mem_cons_self).card_le_sum
        have hM' := ih (fun ν hν ↦ hA ν (List.mem_cons_of_mem μ hν))
          (fun ν hν ↦ hC ν (List.mem_cons_of_mem μ hν))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith
  have hge := hsum_ge L hamp hcard; by_contra hge2
  have h2r : 2 * (r : ℤ) ≤ (L.length : ℤ) * (r : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega : 2 ≤ (L.length : ℤ)) (by omega)
  rcases hstrong with hr2 | hle_r <;> omega
/-- **Mori `bendAndBreakDim` bridge to minimal tangent splittings.** For $1 \le n$ and $d \in
\mathbb{N}$, $M(n, 0, 2, d + 2) \le 1$ forces $d + 1 \le n$, $\mathrm{rk}(\tau_{n, d}) = n \ge 1$,
and $\deg(\tau_{n, d}) \le n + 1$. -/
theorem le_and_sum_minimalTangentSplitting_le_of_bendAndBreakDim_le_one {n d : ℕ}
    (hn : 1 ≤ n) (hbb : bendAndBreakDim n 0 2 ((d : ℤ) + 2) ≤ 1) :
    d + 1 ≤ n ∧ 1 ≤ (minimalTangentSplitting n d).card ∧
      (minimalTangentSplitting n d).sum ≤ (n : ℤ) + 1 := by
  have hle := (bendAndBreakDim_zero_two_le_one_iff n ((d : ℤ) + 2)).mp hbb
  have hnd : d + 1 ≤ n := by omega
  exact ⟨hnd, (card_minimalTangentSplitting hnd).symm ▸ hn,
    (sum_minimalTangentSplitting n d).trans_le hle⟩

/-! ### Part 5: Twisting-Sheaf Realization on `projectiveLine` and Non-Vacuity Witnesses -/
/-- **Twisting-sheaf Euler degree realization on $\mathbb{P}^1_K$.** Over any field $K$, summing
$\deg_K \mathcal{O}_{\mathbb{P}^1_K}(a)$ over $a \in \mu$ recovers $\deg(\mu)$. -/
theorem sum_eulerDegree_twistingSheaf_projectiveLine (K : Type*) [Field K] (μ : Multiset ℤ) :
    (μ.map fun a : ℤ ↦ TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
      (CategoryTheory.ObjectProperty.FullSubcategory.mk
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) a)
        inferInstance :
        TauCeti.AlgebraicGeometry.InvertibleSheaf
          (TauCeti.AlgebraicGeometry.projectiveLine K))).sum = μ.sum := by simp
/-- **Twisting-sheaf global section dimension realization on $\mathbb{P}^1_K$.** Over any field
$K$, summing $\dim_K H^0(\mathbb{P}^1_K, \mathcal{O}_{\mathbb{P}^1_K}(a))$ over $a \in \mu$
recovers $h^0(\mu)$. -/
theorem sum_finrank_cohomology_zero_twistingSheaf_projectiveLine (K : Type*) [Field K]
    (μ : Multiset ℤ) :
    (μ.map fun a : ℤ ↦ Module.finrank K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) a) 0)).sum =
      splittingH0 μ := by
  rw [splittingH0]; congr 1; exact Multiset.map_congr rfl fun a _ ↦
    TauCeti.AlgebraicGeometry.projectiveLine.finrank_cohomology_zero_twistingSheaf K a
/-- Explicit evaluation $\tau_{2, 0} = \{2, 0\}$ on a surface with zero-dimensional VMRT. -/
theorem minimalTangentSplitting_two_zero :
    minimalTangentSplitting 2 0 = ({2, 0} : Multiset ℤ) := by simp [minimalTangentSplitting]
/-- **Semipositive non-ample witness.** $\tau_{2, 0} = \{2, 0\}$ is semipositive of rank $2$ and
degree $2$, yet is not ample. -/
theorem not_isAmpleSplitting_minimalTangentSplitting_two_zero :
    IsSemipositiveSplitting (minimalTangentSplitting 2 0) ∧
      (minimalTangentSplitting 2 0).card = 2 ∧ (minimalTangentSplitting 2 0).sum = 2 ∧
      ¬ IsAmpleSplitting (minimalTangentSplitting 2 0) :=
  ⟨isSemipositiveSplitting_minimalTangentSplitting 2 0, card_minimalTangentSplitting (by decide),
    by simp, fun h ↦ absurd (isAmpleSplitting_minimalTangentSplitting_iff.mp h) (by decide)⟩
/-- **Incomparability witness (forward).** $\{3, 1\}$ and $\{2, 2\}$ have rank $2$ and degree $4$,
yet $\{3, 1\} \not\preceq_{\mathrm{inj}} \{2, 2\}$. -/
theorem not_splittingInjectsInto_three_one_two_two :
    ({3, 1} : Multiset ℤ).card = 2 ∧ ({2, 2} : Multiset ℤ).card = 2 ∧
      ({3, 1} : Multiset ℤ).sum = 4 ∧ ({2, 2} : Multiset ℤ).sum = 4 ∧
      ¬ SplittingInjectsInto ({3, 1} : Multiset ℤ) ({2, 2} : Multiset ℤ) :=
  ⟨by decide, by decide, by decide, by decide, fun h ↦ absurd (h.2 3) (by decide)⟩
/-- **Incomparability witness (reverse).** $\{2, 2\}$ and $\{3, 1\}$ have rank $2$ and degree $4$,
yet $\{2, 2\} \not\preceq_{\mathrm{inj}} \{3, 1\}$. -/
theorem not_splittingInjectsInto_two_two_three_one :
    ({2, 2} : Multiset ℤ).card = 2 ∧ ({3, 1} : Multiset ℤ).card = 2 ∧
      ({2, 2} : Multiset ℤ).sum = 4 ∧ ({3, 1} : Multiset ℤ).sum = 4 ∧
      ¬ SplittingInjectsInto ({2, 2} : Multiset ℤ) ({3, 1} : Multiset ℤ) :=
  ⟨by decide, by decide, by decide, by decide, fun h ↦ absurd (h.2 2) (by decide)⟩
/-- **Negative semipositivity witness.** The negative line-bundle splitting multiset $\{-1\}$ is
not semipositive. -/
theorem not_isSemipositiveSplitting_singleton_neg_one :
    ¬ IsSemipositiveSplitting ({-1} : Multiset ℤ) := by simp
/-- **Semipositivity non-vacuity and non-tautology witnesses.** On `Multiset ℤ`, there exist both
a semipositive splitting multiset ($\tau_{2, 0} = \{2, 0\}$) and a non-semipositive splitting
multiset ($\{-1\}$). -/
theorem exists_isSemipositiveSplitting_and_not :
    (∃ μ : Multiset ℤ, IsSemipositiveSplitting μ) ∧
      (∃ μ : Multiset ℤ, ¬ IsSemipositiveSplitting μ) :=
  ⟨⟨minimalTangentSplitting 2 0, isSemipositiveSplitting_minimalTangentSplitting 2 0⟩,
    ⟨{-1}, not_isSemipositiveSplitting_singleton_neg_one⟩⟩

end AlgebraicGeometry
