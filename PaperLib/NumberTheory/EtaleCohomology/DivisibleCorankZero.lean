module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.NumberTheory.Padics.TensorPrimaryComponent

import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Torsion
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Divisible Étale Cohomology Vanishing, Corank Zero, and Even Algebraic K-Group Comparison

For an algebraic number field $F$, an odd prime $l \ge 3$, and an integer Tate twist $i \ge 2$,
this module formalizes Peter Schneider's Kummer--Bockstein corank-zero equivalence and Christophe
Soulé's $l$-adic Chern comparison between $H^2_{\mathrm{\acute{e}t}}(\mathrm{Spec}\,
\mathcal{O}_F[1/l], \mathbb{Z}_l(i))$, $H^2_{\mathrm{\acute{e}t}}(\mathrm{Spec}\,\mathcal{O}_F[1/l],
\mathbb{Q}_l/\mathbb{Z}_l(i))$, and $K_{2i-2}(\mathcal{O}_F)[l^\infty]$:

1. **Maximal $l$-divisible subgroups and Kummer--Bockstein corank-zero criterion**: supremum-free
   construction of $D_{\max, l}(A)$, equivalence of $D_{\max, l}(A) = 0$ with vanishing of all
   $l$-divisible threads, Nakayama rigidity on $\mathbb{Q}_l$-vector spaces, and equivalence under
   $H^3(\mathbb{Z}_l(i)) = 0$ between $H^2(\mathbb{Q}_l/\mathbb{Z}_l(i)) = 0$,
   $H^2(\mathbb{Q}_l(i)) = 0$, finiteness of $H^2(\mathbb{Z}_l(i))$, and stabilization of
   $|H^2(\mu_{l^m}^{\otimes i})|$.
2. **Level-$m$ Pontryagin character duality and Tate-module vanishing**: contravariant
   $(\mathbb{Z}/l^m\mathbb{Z})$-linear exactness, cardinality equality, biduality on finite
   $l^m$-torsion groups, and equivalence of corank zero with $\varprojlim_m A[l^m] = 0$.
3. **Bézout primary splitting and $l$-adic Chern source**: primary factorization of finite
   abelian groups and $\mathbb{Z}_l \otimes_{\mathbb{Z}} K \simeq_+ K[l^\infty]$ of exact
   order $l^{v_l(|K|)}$.
4. **Ground evaluations and sharpness obstructions**: closed evaluations on $K_2(\mathbb{Z}) \simeq
   \mathbb{Z}/2\mathbb{Z}$ at $l = 3, 5, 7$, $\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$
   at $l = 3$, and $K_4(\mathbb{Z}) = 0$, plus sharpness counterexamples for $\mathbb{Z}_3$, the
   $i = 1$ Hasse--Brauer kernel for $\#S_l \ge 2$, and the even prime $l = 2$ ($\mathrm{cd}_2 = 3$).

## Main declarations

- `IsDivisibleSubgroup`, `maxDivisibleSubgroup`, `HasCorankZero`, `powTorsion`, `powRange`,
  `ratTensorHom`, `ratTensorRange`, `schneider_finiteness_iff_corankZero`,
  `schneider_bockstein_card_stabilizes`.
- `levelDualMap`, `levelBidualEval`, `levelBidualEquiv`, `corankZero_iff_subsingleton_tateModule`.
- `primeToSubgroup`, `bezoutPrimaryEquiv`, `padicChernSource`.
- `gaussTameThree`, `gaussTameFive`, `gaussTameSeven`, `irregularTameThree`, `rognesFourThree`,
  `pruferThreeThread`, `brauerTwoSum`, `brauerPlaceSum`, `brauerDivisibleSum`, `twoAdicParityHom`.

## References

- P. Schneider, *Über gewisse Galoiscohomologiegruppen*, Math. Z. **168** (1979), 181--205.
- C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251--295.
-/

@[expose] public section

namespace NumberTheory.EtaleCohomology.DivisibleCorankZero

open TensorProduct

/-! ### 1. Maximal l-Divisible Subgroups and Schneider's Kummer--Bockstein Criterion -/

section MaximalDivisibleAndBockstein

/-- An additive subgroup $D \le A$ is $l$-divisible if multiplication by $l$ is surjective on
elements of $D$, i.e., for every $z \in D$ there exists $y \in D$ such that $l \cdot y = z$. -/
def IsDivisibleSubgroup (l : ℕ) {A : Type*} [AddCommGroup A] (D : AddSubgroup A) : Prop :=
  ∀ z ∈ D, ∃ y ∈ D, l • y = z
/-- Elementwise unfolding of `IsDivisibleSubgroup`. -/
theorem isDivisibleSubgroup_iff (l : ℕ) {A : Type*} [AddCommGroup A] (D : AddSubgroup A) :
    IsDivisibleSubgroup l D ↔ ∀ z ∈ D, ∃ y ∈ D, l • y = z := Iff.rfl
/-- The trivial subgroup $\bot \le A$ is $l$-divisible for every $l \in \mathbb{N}$. -/
@[scoped simp] theorem isDivisibleSubgroup_bot (l : ℕ) (A : Type*) [AddCommGroup A] :
    IsDivisibleSubgroup l (⊥ : AddSubgroup A) := by
  intro z hz
  rw [AddSubgroup.mem_bot] at hz
  exact ⟨0, AddSubgroup.zero_mem ⊥, by rw [hz, smul_zero]⟩
/-- The whole group $\top \le A$ is $l$-divisible whenever multiplication by $l$ is surjective on
$A$. -/
theorem isDivisibleSubgroup_top_of_surjective {l : ℕ} {A : Type*} [AddCommGroup A]
    (hsurj : ∀ z : A, ∃ y : A, l • y = z) :
    IsDivisibleSubgroup l (⊤ : AddSubgroup A) := by
  intro z _
  obtain ⟨y, hy⟩ := hsurj z
  exact ⟨y, AddSubgroup.mem_top y, hy⟩
/-- Additive homomorphisms preserve $l$-divisible subgroups under forward image. -/
theorem isDivisibleSubgroup_map {l : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {D : AddSubgroup A} (hD : IsDivisibleSubgroup l D) (φ : A →+ B) :
    IsDivisibleSubgroup l (D.map φ) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, hly⟩ := hD z hz
  refine ⟨φ y, ⟨y, hy, rfl⟩, ?_⟩
  rw [← map_nsmul, hly]
private theorem add_mem_divisible_witness {l : ℕ} {A : Type*} [AddCommGroup A]
    {x₁ x₂ : A} {D₁ D₂ : AddSubgroup A}
    (hD₁ : IsDivisibleSubgroup l D₁) (hx₁ : x₁ ∈ D₁)
    (hD₂ : IsDivisibleSubgroup l D₂) (hx₂ : x₂ ∈ D₂) :
    ∃ D : AddSubgroup A, IsDivisibleSubgroup l D ∧ x₁ + x₂ ∈ D := by
  let S : AddSubgroup A :=
    { carrier := {w : A | ∃ a ∈ D₁, ∃ b ∈ D₂, a + b = w}
      zero_mem' := ⟨0, D₁.zero_mem, 0, D₂.zero_mem, add_zero 0⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, D₁.add_mem ha₁ ha₂, b₁ + b₂, D₂.add_mem hb₁ hb₂,
          (add_add_add_comm a₁ b₁ a₂ b₂).symm⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨-a, D₁.neg_mem ha, -b, D₂.neg_mem hb, (neg_add a b).symm⟩ }
  have hS : IsDivisibleSubgroup l S := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', hla⟩ := hD₁ a ha
    obtain ⟨b', hb', hlb⟩ := hD₂ b hb
    exact ⟨a' + b', ⟨a', ha', b', hb', rfl⟩, by rw [smul_add, hla, hlb]⟩
  exact ⟨S, hS, ⟨x₁, hx₁, x₂, hx₂, rfl⟩⟩
/-- Explicit supremum-free greatest $l$-divisible subgroup $D_{\max, l}(A) \le A$, consisting of
all elements belonging to at least one $l$-divisible additive subgroup of $A$. -/
def maxDivisibleSubgroup (l : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | ∃ D : AddSubgroup A, IsDivisibleSubgroup l D ∧ x ∈ D}
  zero_mem' := ⟨⊥, isDivisibleSubgroup_bot l A, AddSubgroup.zero_mem ⊥⟩
  add_mem' := by exact fun ⟨D₁, hD₁, hx₁⟩ ⟨D₂, hD₂, hx₂⟩ ↦ add_mem_divisible_witness hD₁ hx₁ hD₂ hx₂
  neg_mem' := by exact fun ⟨D, hD, hx⟩ ↦ ⟨D, hD, D.neg_mem hx⟩
/-- Membership characterization of `maxDivisibleSubgroup`. -/
@[scoped simp] theorem mem_maxDivisibleSubgroup_iff {l : ℕ} {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ maxDivisibleSubgroup l A ↔
      ∃ D : AddSubgroup A, IsDivisibleSubgroup l D ∧ x ∈ D := Iff.rfl
/-- The subgroup `maxDivisibleSubgroup l A` is itself $l$-divisible. -/
theorem isDivisibleSubgroup_maxDivisibleSubgroup (l : ℕ) (A : Type*) [AddCommGroup A] :
    IsDivisibleSubgroup l (maxDivisibleSubgroup l A) := by
  rintro z ⟨D, hD, hz⟩
  obtain ⟨y, hy, hly⟩ := hD z hz
  exact ⟨y, ⟨D, hD, hy⟩, hly⟩
/-- Every $l$-divisible subgroup $D \le A$ is contained in `maxDivisibleSubgroup l A`. -/
theorem le_maxDivisibleSubgroup {l : ℕ} {A : Type*} [AddCommGroup A] {D : AddSubgroup A}
    (hD : IsDivisibleSubgroup l D) :
    D ≤ maxDivisibleSubgroup l A :=
  fun _ hx ↦ ⟨D, hD, hx⟩
/-- Every additive homomorphism maps `maxDivisibleSubgroup l A` into `maxDivisibleSubgroup l B`.
-/
theorem map_maxDivisibleSubgroup_le {l : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) :
    (maxDivisibleSubgroup l A).map φ ≤ maxDivisibleSubgroup l B :=
  le_maxDivisibleSubgroup
    (isDivisibleSubgroup_map (isDivisibleSubgroup_maxDivisibleSubgroup l A) φ)
/-- Additive equivalences transport `maxDivisibleSubgroup` onto `maxDivisibleSubgroup`. -/
theorem maxDivisibleSubgroup_map_equiv {l : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) :
    (maxDivisibleSubgroup l A).map e.toAddMonoidHom = maxDivisibleSubgroup l B := by
  refine le_antisymm (map_maxDivisibleSubgroup_le e.toAddMonoidHom) ?_
  intro b hb
  have hpre : b ∈ ((maxDivisibleSubgroup l B).map e.symm.toAddMonoidHom).map e.toAddMonoidHom :=
    ⟨e.symm b, ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩
  exact AddSubgroup.map_mono (map_maxDivisibleSubgroup_le e.symm.toAddMonoidHom) hpre
/-- The greatest $l$-divisible subgroup of $A$ equals $\top$ if and only if multiplication by $l$
is surjective on $A$. -/
theorem maxDivisibleSubgroup_eq_top_iff (l : ℕ) (A : Type*) [AddCommGroup A] :
    maxDivisibleSubgroup l A = ⊤ ↔ ∀ z : A, ∃ y : A, l • y = z := by
  refine ⟨fun htop z ↦ ?_, fun hsurj ↦ ?_⟩
  · have hz : z ∈ maxDivisibleSubgroup l A := htop.symm ▸ AddSubgroup.mem_top z
    obtain ⟨y, _, hly⟩ := isDivisibleSubgroup_maxDivisibleSubgroup l A z hz
    exact ⟨y, hly⟩
  · exact top_unique (le_maxDivisibleSubgroup (isDivisibleSubgroup_top_of_surjective hsurj))
/-- On any $\mathbb{Q}_l$-vector space $V$ with prime $l$, multiplication by $l$ is surjective and
`maxDivisibleSubgroup l V` equals $\top$. -/
theorem maxDivisibleSubgroup_padic_eq_top (l : ℕ) [hp : Fact l.Prime]
    (V : Type*) [AddCommGroup V] [Module ℚ_[l] V] :
    maxDivisibleSubgroup l V = ⊤ := by
  rw [maxDivisibleSubgroup_eq_top_iff]
  intro v
  have hl_ne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨((l : ℚ_[l])⁻¹) • v, ?_⟩
  have hcast : l • (((l : ℚ_[l])⁻¹) • v) = ((l : ℚ_[l]) * (l : ℚ_[l])⁻¹) • v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul]
  rw [hcast, mul_inv_cancel₀ hl_ne, one_smul]
/-- An additive commutative group $A$ has $l$-adic corank zero if its maximal $l$-divisible
subgroup $D_{\max, l}(A)$ is trivial. -/
def HasCorankZero (l : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  maxDivisibleSubgroup l A = ⊥
/-- Unfolding equivalence for `HasCorankZero`. -/
@[scoped simp] theorem hasCorankZero_iff (l : ℕ) (A : Type*) [AddCommGroup A] :
    HasCorankZero l A ↔ maxDivisibleSubgroup l A = ⊥ := Iff.rfl
/-- An abelian group $A$ has $l$-adic corank zero if and only if every $l$-divisible subgroup of
$A$ is trivial. -/
theorem hasCorankZero_iff_forall_eq_bot (l : ℕ) (A : Type*) [AddCommGroup A] :
    HasCorankZero l A ↔ ∀ D : AddSubgroup A, IsDivisibleSubgroup l D → D = ⊥ := by
  refine ⟨fun h0 D hD ↦ le_bot_iff.mp (h0 ▸ le_maxDivisibleSubgroup hD), fun hall ↦ ?_⟩
  exact hall (maxDivisibleSubgroup l A) (isDivisibleSubgroup_maxDivisibleSubgroup l A)
/-- Every subsingleton additive group has $l$-adic corank zero. -/
theorem hasCorankZero_of_subsingleton (l : ℕ) (A : Type*) [AddCommGroup A] [Subsingleton A] :
    HasCorankZero l A :=
  Subsingleton.elim (maxDivisibleSubgroup l A) ⊥
/-- Corank zero descends along injective additive homomorphisms. -/
theorem hasCorankZero_of_injective {l : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {φ : A →+ B} (hφ : Function.Injective φ) (hB : HasCorankZero l B) :
    HasCorankZero l A := by
  rw [HasCorankZero, eq_bot_iff]
  intro a ha
  have hmap : φ a ∈ maxDivisibleSubgroup l B := map_maxDivisibleSubgroup_le φ ⟨a, ha, rfl⟩
  rw [hB, AddSubgroup.mem_bot] at hmap
  exact AddSubgroup.mem_bot.mpr (hφ (hmap.trans (map_zero φ).symm))
/-- Additive equivalences preserve `HasCorankZero`. -/
theorem hasCorankZero_congr {l : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    HasCorankZero l A ↔ HasCorankZero l B :=
  ⟨hasCorankZero_of_injective (φ := e.symm.toAddMonoidHom) e.symm.injective,
   hasCorankZero_of_injective (φ := e.toAddMonoidHom) e.injective⟩
private theorem iterate_divisible_pow {l : ℕ} {A : Type*} [AddCommGroup A] {D : AddSubgroup A}
    (hD : IsDivisibleSubgroup l D) :
    ∀ (m : ℕ) {z : A}, z ∈ D → ∃ y ∈ D, (l ^ m) • y = z
  | 0, z, hz => ⟨z, hz, by rw [pow_zero, one_smul]⟩
  | m + 1, z, hz => by
    obtain ⟨w, hw, hlw⟩ := iterate_divisible_pow hD m hz
    obtain ⟨y, hy, hly⟩ := hD w hw
    refine ⟨y, hy, ?_⟩
    rw [pow_succ, mul_smul, hly, hlw]
/-- Any abelian group annihilated by $l^m$ has $l$-adic corank zero. -/
theorem hasCorankZero_of_pow_annihilated {l m : ℕ} {A : Type*} [AddCommGroup A]
    (hann : ∀ x : A, (l ^ m) • x = 0) :
    HasCorankZero l A := by
  rw [HasCorankZero, eq_bot_iff]
  intro x hx
  obtain ⟨y, _, hly⟩ :=
    iterate_divisible_pow (isDivisibleSubgroup_maxDivisibleSubgroup l A) m hx
  rw [← hly, hann y, AddSubgroup.mem_bot]
/-- Every finite additive $l$-group (`IsAddPGroup l A`) has $l$-adic corank zero. -/
theorem hasCorankZero_of_finite_pGroup {l : ℕ} {A : Type*} [AddCommGroup A]
    [Finite A] (hP : IsAddPGroup l A) :
    HasCorankZero l A := by
  classical
  let instFintype : Fintype A := Fintype.ofFinite A
  choose k hk using hP
  let m : ℕ := Finset.univ.sup k
  refine hasCorankZero_of_pow_annihilated (m := m) fun x ↦ ?_
  have hle : k x ≤ m := Finset.le_sup (Finset.mem_univ x)
  have hsplit : m = (m - k x) + k x := (Nat.sub_add_cancel hle).symm
  rw [hsplit, pow_add, mul_smul, hk x, smul_zero]
/-- Thread characterization of corank zero: $D_{\max, l}(A) = 0$ if and only if every
$l$-divisible sequence $f : \mathbb{N} \to A$ satisfying $l \cdot f(m + 1) = f(m)$ for all $m \in
\mathbb{N}$ is identically zero. -/
theorem hasCorankZero_iff_forall_thread_eq_zero (l : ℕ) (A : Type*) [AddCommGroup A] :
    HasCorankZero l A ↔ ∀ f : ℕ → A, (∀ m : ℕ, l • f (m + 1) = f m) → f = 0 := by
  refine ⟨fun hzero f hf ↦ ?_, fun hthread ↦ ?_⟩
  · let D : AddSubgroup A := AddSubgroup.closure (Set.range f)
    have hD : IsDivisibleSubgroup l D := by
      intro z hz
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ ∃ y ∈ D, l • y = w) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨m, rfl⟩
        exact ⟨f (m + 1), AddSubgroup.subset_closure ⟨m + 1, rfl⟩, hf m⟩
      · exact ⟨0, D.zero_mem, smul_zero l⟩
      · rintro w₁ w₂ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
        exact ⟨y₁ + y₂, D.add_mem hy₁ hy₂, by rw [smul_add, h₁, h₂]⟩
      · rintro w _ ⟨y, hy, h⟩
        exact ⟨-y, D.neg_mem hy, by rw [smul_neg, h]⟩
    have hbot : D = ⊥ := (hasCorankZero_iff_forall_eq_bot l A).mp hzero D hD
    ext m
    have hmem : f m ∈ D := AddSubgroup.subset_closure ⟨m, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hmem
  · rw [HasCorankZero, eq_bot_iff]
    intro x hx
    have hdiv := isDivisibleSubgroup_maxDivisibleSubgroup l A
    have hex : ∀ u : maxDivisibleSubgroup l A, ∃ v : maxDivisibleSubgroup l A, l • v.1 = u.1 :=
      fun u ↦
        let ⟨y, hy, hly⟩ := hdiv u.1 u.2
        ⟨⟨y, hy⟩, hly⟩
    let step : maxDivisibleSubgroup l A → maxDivisibleSubgroup l A := fun u ↦ (hex u).choose
    have hstep : ∀ u : maxDivisibleSubgroup l A, l • (step u).1 = u.1 :=
      fun u ↦ (hex u).choose_spec
    let g : ℕ → maxDivisibleSubgroup l A := fun m ↦ Nat.rec ⟨x, hx⟩ (fun _ u ↦ step u) m
    have hf0 : (fun m ↦ (g m).1) = 0 := hthread (fun m ↦ (g m).1) fun m ↦ hstep (g m)
    exact AddSubgroup.mem_bot.mpr (congrFun hf0 0)
/-- The $l^m$-torsion subgroup $A[l^m] = \{x \in A \mid l^m \cdot x = 0\}$ of an additive
commutative group $A$. -/
def powTorsion (l m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | (l ^ m) • x = 0}
  zero_mem' := smul_zero (l ^ m)
  add_mem' {x y} hx hy := by
    change (l ^ m) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change (l ^ m) • (-x) = 0
    rw [smul_neg, hx, neg_zero]
/-- Membership characterization of `powTorsion`. -/
@[scoped simp] theorem mem_powTorsion_iff {l m : ℕ} {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ powTorsion l m A ↔ (l ^ m) • x = 0 := Iff.rfl
/-- Monotonicity of $l^m$-torsion subgroups in the level $m$. -/
theorem powTorsion_mono {l m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (A : Type*) [AddCommGroup A] :
    powTorsion l m₁ A ≤ powTorsion l m₂ A := fun x hx ↦ by
  rw [mem_powTorsion_iff] at hx ⊢
  rw [← Nat.sub_add_cancel hm, pow_add, mul_smul, hx, smul_zero]
/-- When $l^m$ annihilates $A$, `powTorsion l m A` equals $\top$ and has order `Nat.card A`. -/
theorem natCard_powTorsion_of_annihilated {l m : ℕ} {A : Type*} [AddCommGroup A]
    (hann : ∀ x : A, (l ^ m) • x = 0) :
    powTorsion l m A = ⊤ ∧ Nat.card (powTorsion l m A) = Nat.card A := by
  have htop : powTorsion l m A = ⊤ := eq_top_iff.mpr fun x _ ↦ hann x
  exact ⟨htop, htop ▸ Nat.card_congr AddSubgroup.topEquiv.toEquiv⟩
/-- The $l^m$-multiples subgroup $l^m A = \{x \in A \mid \exists y \in A,\ l^m \cdot y = x\}$. -/
def powRange (l m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | ∃ y : A, (l ^ m) • y = x}
  zero_mem' := ⟨0, smul_zero (l ^ m)⟩
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [smul_add, hy₁, hy₂]⟩
  neg_mem' := fun ⟨y, hy⟩ ↦ ⟨-y, by rw [smul_neg, hy]⟩
/-- Membership characterization of `powRange`. -/
@[scoped simp] theorem mem_powRange_iff {l m : ℕ} {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ powRange l m A ↔ ∃ y : A, (l ^ m) • y = x := Iff.rfl
/-- Antitonicity of $l^m A$ in the exponent $m$. -/
theorem powRange_antitone {l m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (A : Type*) [AddCommGroup A] :
    powRange l m₂ A ≤ powRange l m₁ A := fun _ ⟨y, hy⟩ ↦
  ⟨(l ^ (m₂ - m₁)) • y, by rw [← mul_smul, ← pow_add, add_comm, Nat.sub_add_cancel hm, hy]⟩
/-- When $l^m$ annihilates $A$, `powRange l m A` vanishes and $|A / l^m A| = |A|$. -/
theorem natCard_quotient_powRange_of_annihilated {l m : ℕ} {A : Type*} [AddCommGroup A]
    (hann : ∀ x : A, (l ^ m) • x = 0) :
    powRange l m A = ⊥ ∧ Nat.card (A ⧸ powRange l m A) = Nat.card A := by
  have hbot : powRange l m A = ⊥ := eq_bot_iff.mpr fun _ ⟨y, hy⟩ ↦
    AddSubgroup.mem_bot.mpr (hy.symm.trans (hann y))
  let fLift : (A ⧸ powRange l m A) →+ A :=
    QuotientAddGroup.lift (powRange l m A) (AddMonoidHom.id A)
      fun _ hx ↦ AddSubgroup.mem_bot.mp (hbot ▸ hx)
  refine ⟨hbot, Nat.card_congr (AddEquiv.ofBijective fLift ⟨fun q₁ q₂ hq ↦ ?_,
    fun a ↦ ⟨QuotientAddGroup.mk a, rfl⟩⟩).toEquiv⟩
  obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
  obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
  exact congrArg QuotientAddGroup.mk hq
private theorem padicInt_isUnit_natCast_of_coprime {l u : ℕ} [hp : Fact l.Prime]
    (hcop : Nat.Coprime l u) :
    IsUnit (u : ℤ_[l]) :=
  PadicInt.isUnit_natCast_iff.mpr (hp.out.coprime_iff_not_dvd.mp hcop)
/-- Every finite $\mathbb{Z}_l$-module is an additive $l$-group (`IsAddPGroup l M`) of prime-power
cardinality `l ^ padicValNat l (Nat.card M)`. -/
theorem isAddPGroup_of_finite_padicInt_module (l : ℕ) [hp : Fact l.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[l] M] [Finite M] :
    IsAddPGroup l M ∧ Nat.card M = l ^ padicValNat l (Nat.card M) := by
  have hP : IsAddPGroup l M := by
    intro x
    have hfin : IsOfFinAddOrder x := isOfFinAddOrder_of_finite x
    obtain ⟨k, u, hndvd, hord⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hfin.addOrderOf_pos.ne' l hp.out.ne_one
    have hcop : Nat.Coprime l u := hp.out.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨unitU, hunitU⟩ := padicInt_isUnit_natCast_of_coprime hcop
    have hzero : (u : ℤ_[l]) • ((l ^ k) • x) = 0 := by
      rw [Nat.cast_smul_eq_nsmul ℤ_[l], ← mul_smul, mul_comm, ← hord]
      exact addOrderOf_nsmul_eq_zero x
    refine ⟨k, ?_⟩
    have hinv := congrArg (((unitU⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) • ·) hzero
    rw [smul_zero, ← mul_smul, ← hunitU, Units.inv_mul, one_smul] at hinv
    exact hinv
  obtain ⟨r, hr⟩ := IsAddPGroup.iff_card.mp hP
  refine ⟨hP, ?_⟩
  rw [hr, Nat.padicValNat_def, multiplicity_base_pow hp.out.one_lt r]
/-- A finitely generated $\mathbb{Z}_l$-module $M$ whose elements are $l$-power torsion is finite.
-/
theorem finite_of_padicInt_module_isAddPGroup (l : ℕ) [hp : Fact l.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M]
    (hP : IsAddPGroup l M) :
    Finite M := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[l]) (M := M)
  choose k hk using fun s : S ↦ hP s.1
  let m₀ : ℕ := Finset.univ.sup k
  have hannS : ∀ s : S, (l ^ m₀) • s.1 = 0 := by
    intro s
    have hle : k s ≤ m₀ := Finset.le_sup (Finset.mem_univ s)
    have hsplit : m₀ = (m₀ - k s) + k s := (Nat.sub_add_cancel hle).symm
    rw [hsplit, pow_add, mul_smul, hk s, smul_zero]
  have hann : ∀ x : M, (l ^ m₀) • x = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℤ_[l] (S : Set M) := hS.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ (l ^ m₀) • y = 0)
      (fun s hs ↦ hannS ⟨s, hs⟩) (smul_zero (l ^ m₀))
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
      (fun r y _ hy ↦ by
        rw [← Nat.cast_smul_eq_nsmul ℤ_[l], smul_comm, Nat.cast_smul_eq_nsmul ℤ_[l], hy, smul_zero])
      hx
  let coeffMap : (S → ZMod (l ^ m₀)) → M := fun u ↦ ∑ s : S, (u s).val • s.1
  have hsurj : Function.Surjective coeffMap := by
    intro x
    have hx : x ∈ Submodule.span ℤ_[l] (S : Set M) := hS.symm ▸ Submodule.mem_top
    obtain ⟨c, hcx⟩ := Submodule.mem_span_finset'.mp hx
    refine ⟨fun s ↦ PadicInt.toZModPow m₀ (c s), ?_⟩
    rw [← hcx]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hker : c s - ((PadicInt.toZModPow m₀ (c s)).val : ℤ_[l]) ∈
        RingHom.ker (PadicInt.toZModPow m₀) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    obtain ⟨q, hq⟩ := hker
    have hc_eq : c s = ((PadicInt.toZModPow m₀ (c s)).val : ℤ_[l]) + (l : ℤ_[l]) ^ m₀ * q := by
      linear_combination hq
    conv_rhs => rw [hc_eq]
    rw [add_smul, Nat.cast_smul_eq_nsmul ℤ_[l], mul_comm, mul_smul, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul ℤ_[l], hann s.1, smul_zero, add_zero]
  have instNeZeroPow : NeZero (l ^ m₀) := ⟨pow_ne_zero m₀ hp.out.ne_zero⟩
  exact Finite.of_surjective coeffMap hsurj
/-- A finitely generated $\mathbb{Z}_l$-module is finite if and only if it is an additive
$l$-group. -/
theorem finite_iff_isAddPGroup_padicInt_module (l : ℕ) [Fact l.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M] :
    Finite M ↔ IsAddPGroup l M :=
  ⟨fun _ ↦ (isAddPGroup_of_finite_padicInt_module l M).1,
   finite_of_padicInt_module_isAddPGroup l M⟩
/-- Nakayama vanishing for $\mathbb{Q}_l$-vector spaces: any $\mathbb{Q}_l$-vector space $V$ whose
underlying $\mathbb{Z}_l$-module is finitely generated must be trivial. -/
theorem subsingleton_padic_of_module_finite (l : ℕ) [hp : Fact l.Prime]
    (V : Type*) [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V]
    [IsScalarTower ℤ_[l] ℚ_[l] V] [Module.Finite ℤ_[l] V] :
    Subsingleton V := by
  have hl_ne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hle : (⊤ : Submodule ℤ_[l] V) ≤
      IsLocalRing.maximalIdeal ℤ_[l] • (⊤ : Submodule ℤ_[l] V) := by
    intro v _
    rw [PadicInt.maximalIdeal_eq_span_p]
    have hv_eq : (l : ℤ_[l]) • (((l : ℚ_[l])⁻¹) • v) = v := by
      rw [← algebraMap_smul ℚ_[l] (l : ℤ_[l]), map_natCast, smul_smul, mul_inv_cancel₀ hl_ne,
        one_smul]
    rw [← hv_eq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (l : ℤ_[l])) Submodule.mem_top
  have hfg : (⊤ : Submodule ℤ_[l] V).FG := Module.Finite.fg_top
  have hjac : IsLocalRing.maximalIdeal ℤ_[l] ≤ Ring.jacobson ℤ_[l] := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal ℤ_[l])
  have hbot : (⊤ : Submodule ℤ_[l] V) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal ℤ_[l]) ⊤ hfg hle hjac
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  have hv : v ∈ (⊥ : Submodule ℤ_[l] V) := hbot ▸ Submodule.mem_top
  exact (Submodule.mem_bot ℤ_[l]).mp hv
/-- Canonical rationalization $\mathbb{Z}_l$-linear map $M \to \mathbb{Q}_l \otimes_{\mathbb{Z}_l}
M$ sending $x \mapsto 1 \otimes x$. -/
noncomputable def ratTensorHom (l : ℕ) [Fact l.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[l] M] : M →ₗ[ℤ_[l]] (ℚ_[l] ⊗[ℤ_[l]] M) :=
  TensorProduct.mk ℤ_[l] ℚ_[l] M 1
/-- Evaluation of `ratTensorHom` at $x \in M$. -/
@[scoped simp] theorem ratTensorHom_apply (l : ℕ) [Fact l.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] (x : M) :
    ratTensorHom l M x = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x := rfl
/-- An element $x \in M$ lies in the kernel of `ratTensorHom l M` if and only if $x$ is $l$-power
torsion (`∃ k, (l ^ k) • x = 0`). -/
theorem mem_ker_ratTensorHom_iff (l : ℕ) [hp : Fact l.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[l] M] (x : M) :
    x ∈ LinearMap.ker (ratTensorHom l M) ↔ ∃ k : ℕ, (l ^ k) • x = 0 := by
  rw [LinearMap.mem_ker, ratTensorHom_apply]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hbc : IsBaseChange ℚ_[l] (TensorProduct.mk ℤ_[l] ℚ_[l] M 1) :=
      TensorProduct.isBaseChange ℤ_[l] M ℚ_[l]
    have hloc : IsLocalizedModule (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] M 1) :=
      (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ_[l]) ℚ_[l] _).mpr hbc
    have heq : TensorProduct.mk ℤ_[l] ℚ_[l] M 1 x = TensorProduct.mk ℤ_[l] ℚ_[l] M 1 0 :=
      h0.trans (map_zero (TensorProduct.mk ℤ_[l] ℚ_[l] M 1)).symm
    obtain ⟨⟨s, hs⟩, hsx⟩ :=
      (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ_[l])
        (TensorProduct.mk ℤ_[l] ℚ_[l] M 1)).mp heq
    rw [smul_zero] at hsx
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
    have hu := PadicInt.unitCoeff_spec hs0
    refine ⟨s.valuation, ?_⟩
    have h1 : (↑(PadicInt.unitCoeff hs0) * (l : ℤ_[l]) ^ s.valuation) • x = 0 := hu ▸ hsx
    rw [mul_smul] at h1
    have h2 : ((l : ℤ_[l]) ^ s.valuation) • x = 0 := by
      have hinv := congrArg ((↑(PadicInt.unitCoeff hs0)⁻¹ : ℤ_[l]) • ·) h1
      rw [smul_zero, ← mul_smul, Units.inv_mul, one_smul] at hinv
      exact hinv
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[l]] at h2
  · rintro ⟨k, hk⟩
    have hl_ne : ((l : ℚ_[l]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hone : (1 : ℚ_[l]) = ((l : ℤ_[l]) ^ k) • (((l : ℚ_[l]) ^ k)⁻¹ : ℚ_[l]) := by
      rw [← algebraMap_smul ℚ_[l], smul_eq_mul, map_pow, map_natCast, mul_inv_cancel₀ hl_ne]
    have hk' : ((l : ℤ_[l]) ^ k) • x = 0 := by
      rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[l]]
    rw [hone, smul_tmul, hk', tmul_zero]
/-- Additive image subgroup of $M \to \mathbb{Q}_l \otimes_{\mathbb{Z}_l} M$, whose quotient
models the divisible Kummer--Bockstein cokernel $(\mathbb{Q}_l \otimes_{\mathbb{Z}_l} M) /
\mathrm{im}(M)$. -/
noncomputable def ratTensorRange (l : ℕ) [Fact l.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[l] M] : AddSubgroup (ℚ_[l] ⊗[ℤ_[l]] M) :=
  (LinearMap.range (ratTensorHom l M)).toAddSubgroup
/-- The canonical quotient $(\mathbb{Q}_l \otimes_{\mathbb{Z}_l} M) / \mathrm{ratTensorRange}$ is
always $l$-divisible (`maxDivisibleSubgroup` equals $\top$). -/
theorem maxDivisibleSubgroup_quotient_ratTensorRange (l : ℕ) [Fact l.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[l] M] :
    maxDivisibleSubgroup l ((ℚ_[l] ⊗[ℤ_[l]] M) ⧸ ratTensorRange l M) = ⊤ := by
  rw [maxDivisibleSubgroup_eq_top_iff]
  intro q
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
  have htop := (maxDivisibleSubgroup_eq_top_iff l (ℚ_[l] ⊗[ℤ_[l]] M)).mp
    (maxDivisibleSubgroup_padic_eq_top l (ℚ_[l] ⊗[ℤ_[l]] M))
  obtain ⟨w, rfl⟩ := htop v
  exact ⟨QuotientAddGroup.mk w,
    (map_nsmul (QuotientAddGroup.mk' (ratTensorRange l M)) l w).symm⟩
/-- **Schneider's Kummer--Bockstein surjectivity and divisibility under $\mathrm{cd}_l = 2$**:
given $H^2(\mathbb{Z}_l(i)) \xrightarrow{p_\infty} H^2(\mathbb{Q}_l(i)) \xrightarrow{q_\infty}
H^2(\mathbb{Q}_l/\mathbb{Z}_l(i)) \xrightarrow{\beta_\infty} H^3(\mathbb{Z}_l(i))$ exact with
$H^3(\mathbb{Z}_l(i))$ subsingleton and $H^2(\mathbb{Q}_l(i))$ a $\mathbb{Q}_l$-vector space,
$q_\infty$ is surjective and $H^2(\mathbb{Q}_l/\mathbb{Z}_l(i))$ is $l$-divisible. -/
theorem schneider_kummer_surjective_and_divisible (l : ℕ) [Fact l.Prime]
    {H2Ql H2Div H3Zl : Type*} [AddCommGroup H2Ql] [Module ℚ_[l] H2Ql]
    [AddCommGroup H2Div] [AddCommGroup H3Zl] [Subsingleton H3Zl]
    {qInf : H2Ql →+ H2Div} {betaInf : H2Div →+ H3Zl}
    (hex : Function.Exact qInf betaInf) :
    Function.Surjective qInf ∧ maxDivisibleSubgroup l H2Div = ⊤ := by
  have hsurj : Function.Surjective qInf := fun u ↦ (hex u).mp (Subsingleton.elim (betaInf u) 0)
  refine ⟨hsurj, (maxDivisibleSubgroup_eq_top_iff l H2Div).mpr fun u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hsurj u
  obtain ⟨w, rfl⟩ := (maxDivisibleSubgroup_eq_top_iff l H2Ql).mp
    (maxDivisibleSubgroup_padic_eq_top l H2Ql) v
  exact ⟨qInf w, (map_nsmul qInf l w).symm⟩
/-- Under strict cohomological dimension $2$ (`Subsingleton H3Zl`), vanishing of rational second
cohomology $H^2(\mathbb{Q}_l(i)) = 0$ forces $H^2(\mathbb{Q}_l/\mathbb{Z}_l(i)) = 0$ and corank
zero. -/
theorem schneider_subsingleton_of_rat_vanishing (l : ℕ) [Fact l.Prime]
    {H2Ql H2Div H3Zl : Type*} [AddCommGroup H2Ql] [Module ℚ_[l] H2Ql] [Subsingleton H2Ql]
    [AddCommGroup H2Div] [AddCommGroup H3Zl] [Subsingleton H3Zl]
    {qInf : H2Ql →+ H2Div} {betaInf : H2Div →+ H3Zl}
    (hex : Function.Exact qInf betaInf) :
    Subsingleton H2Div ∧ HasCorankZero l H2Div := by
  obtain ⟨hsurj, _⟩ := schneider_kummer_surjective_and_divisible l hex
  have hsub : Subsingleton H2Div := hsurj.subsingleton
  exact ⟨hsub, hasCorankZero_of_subsingleton l H2Div⟩
/-- **Schneider's Lemma 3 bidirectional corank-zero and finiteness equivalence**: in an exact
Kummer--Bockstein sequence $H^2(\mathbb{Z}_l(i)) \xrightarrow{p_\infty} H^2(\mathbb{Q}_l(i))
\xrightarrow{q_\infty} H^2(\mathbb{Q}_l/\mathbb{Z}_l(i)) \xrightarrow{\beta_\infty}
H^3(\mathbb{Z}_l(i))$ with finitely generated $\mathbb{Z}_l$-module $H^2(\mathbb{Z}_l(i))$,
$\mathbb{Z}_l$-linear rationalization $p_\infty$ having $l$-torsion kernel and $l$-power cokernel,
and $H^3(\mathbb{Z}_l(i)) = 0$: $H^2(\mathbb{Q}_l/\mathbb{Z}_l(i))$ has corank zero iff
$H^2(\mathbb{Q}_l/\mathbb{Z}_l(i)) = 0$ iff $H^2(\mathbb{Q}_l(i)) = 0$ iff $H^2(\mathbb{Z}_l(i))$
is finite. -/
theorem schneider_finiteness_iff_corankZero (l : ℕ) [hp : Fact l.Prime]
    {H2Zl H2Ql H2Div H3Zl : Type*} [AddCommGroup H2Zl] [Module ℤ_[l] H2Zl]
    [Module.Finite ℤ_[l] H2Zl] [AddCommGroup H2Ql] [Module ℚ_[l] H2Ql] [Module ℤ_[l] H2Ql]
    [IsScalarTower ℤ_[l] ℚ_[l] H2Ql] [AddCommGroup H2Div] [AddCommGroup H3Zl] [Subsingleton H3Zl]
    {pInf : H2Zl →ₗ[ℤ_[l]] H2Ql} {qInf : H2Ql →+ H2Div} {betaInf : H2Div →+ H3Zl}
    (hex₁ : Function.Exact pInf.toAddMonoidHom qInf) (hex₂ : Function.Exact qInf betaInf)
    (hker : ∀ x : H2Zl, pInf x = 0 → ∃ k : ℕ, (l ^ k) • x = 0)
    (hcoker : ∀ v : H2Ql, ∃ k : ℕ, ∃ x : H2Zl, (l ^ k) • v = pInf x) :
    (HasCorankZero l H2Div ↔ Subsingleton H2Div) ∧ (Subsingleton H2Div ↔ Subsingleton H2Ql) ∧
      (Subsingleton H2Ql ↔ Finite H2Zl) := by
  obtain ⟨hqSurj, hdivTop⟩ := schneider_kummer_surjective_and_divisible l hex₂
  have h1 : HasCorankZero l H2Div ↔ Subsingleton H2Div :=
    ⟨fun hcor ↦ subsingleton_of_forall_eq 0 fun u ↦
        AddSubgroup.mem_bot.mp (hcor ▸ hdivTop ▸ AddSubgroup.mem_top u),
     fun _ ↦ hasCorankZero_of_subsingleton l H2Div⟩
  have h2 : Subsingleton H2Div ↔ Subsingleton H2Ql := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ hqSurj.subsingleton⟩
    have hpSurj : Function.Surjective pInf := fun v ↦ (hex₁ v).mp (Subsingleton.elim (qInf v) 0)
    have instFinQl : Module.Finite ℤ_[l] H2Ql := Module.Finite.of_surjective pInf hpSurj
    exact subsingleton_padic_of_module_finite l H2Ql
  have h3 : Subsingleton H2Ql ↔ Finite H2Zl := by
    refine ⟨fun hSubQl ↦ ?_, fun hFinZl ↦ ?_⟩
    · refine finite_of_padicInt_module_isAddPGroup l H2Zl fun x ↦ ?_
      exact hker x (Subsingleton.elim (pInf x) 0)
    · refine subsingleton_of_forall_eq 0 fun v ↦ ?_
      obtain ⟨k, x, hkx⟩ := hcoker v
      obtain ⟨hP, _⟩ := isAddPGroup_of_finite_padicInt_module l H2Zl
      obtain ⟨m, hmx⟩ := hP x
      have hv0 : (l ^ (m + k)) • v = 0 := by
        rw [pow_add, mul_smul, hkx, ← map_nsmul pInf, hmx, map_zero]
      have hl_ne : ((l : ℚ_[l]) ^ (m + k)) ≠ 0 :=
        pow_ne_zero (m + k) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [← Nat.cast_smul_eq_nsmul ℚ_[l], Nat.cast_pow] at hv0
      have hinv := congrArg ((((l : ℚ_[l]) ^ (m + k))⁻¹) • ·) hv0
      rwa [smul_zero, smul_smul, inv_mul_cancel₀ hl_ne, one_smul] at hinv
  exact ⟨h1, h2, h3⟩
/-- Specialization of `schneider_finiteness_iff_corankZero` to the canonical $\mathbb{Q}_l$-tensor
rationalization $M \to \mathbb{Q}_l \otimes_{\mathbb{Z}_l} M \to (\mathbb{Q}_l
\otimes_{\mathbb{Z}_l} M) / \mathrm{im}(M)$. -/
theorem schneider_canonical_divisible_quotient (l : ℕ) [Fact l.Prime]
    (M : Type*) [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M] :
    (HasCorankZero l ((ℚ_[l] ⊗[ℤ_[l]] M) ⧸ ratTensorRange l M) ↔
        Subsingleton ((ℚ_[l] ⊗[ℤ_[l]] M) ⧸ ratTensorRange l M)) ∧
      (Subsingleton ((ℚ_[l] ⊗[ℤ_[l]] M) ⧸ ratTensorRange l M) ↔ Finite M) := by
  let qInf : (ℚ_[l] ⊗[ℤ_[l]] M) →+ ((ℚ_[l] ⊗[ℤ_[l]] M) ⧸ ratTensorRange l M) :=
    QuotientAddGroup.mk' (ratTensorRange l M)
  let betaInf : ((ℚ_[l] ⊗[ℤ_[l]] M) ⧸ ratTensorRange l M) →+ (⊥ : AddSubgroup ℤ) := 0
  have hex₁ : Function.Exact (ratTensorHom l M).toAddMonoidHom qInf := fun v ↦ by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl
  have hex₂ : Function.Exact qInf betaInf := fun q ↦
    ⟨fun _ ↦ QuotientAddGroup.mk_surjective q, fun _ ↦ rfl⟩
  have hker : ∀ x : M, ratTensorHom l M x = 0 → ∃ k : ℕ, (l ^ k) • x = 0 :=
    fun x hx ↦ (mem_ker_ratTensorHom_iff l x).mp hx
  have hcoker : ∀ v : ℚ_[l] ⊗[ℤ_[l]] M, ∃ k : ℕ, ∃ x : M, (l ^ k) • v = ratTensorHom l M x := by
    intro v
    refine TensorProduct.inductionOn v ?_ ?_
    · intro q m
      obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℤ_[l]) q
      dsimp only at hq
      rw [← hq]
      have hs0 : (s : ℤ_[l]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
      let u : ℤ_[l]ˣ := PadicInt.unitCoeff hs0
      let kv : ℕ := (s : ℤ_[l]).valuation
      have hu : (s : ℤ_[l]) = ↑u * (l : ℤ_[l]) ^ kv := PadicInt.unitCoeff_spec hs0
      refine ⟨kv, (a * ↑u⁻¹) • m, ?_⟩
      have hmul : ((l : ℤ_[l]) ^ kv : ℤ_[l]) = (s : ℤ_[l]) * ↑u⁻¹ := by
        rw [hu, mul_right_comm, Units.mul_inv, one_mul]
      have hq_mul : (l ^ kv) • IsLocalization.mk' ℚ_[l] a s =
          algebraMap ℤ_[l] ℚ_[l] (a * ↑u⁻¹) := by
        rw [nsmul_eq_mul, Nat.cast_pow, ← map_natCast (algebraMap ℤ_[l] ℚ_[l]), ← map_pow, hmul,
          map_mul, mul_right_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm (s : ℤ_[l]) a,
          IsLocalization.mk'_mul_cancel_right, ← map_mul]
      rw [smul_tmul', hq_mul, Algebra.algebraMap_eq_smul_one, smul_tmul, ratTensorHom_apply]
    · rintro v₁ v₂ ⟨k₁, x₁, h₁⟩ ⟨k₂, x₂, h₂⟩
      refine ⟨k₁ + k₂, (l ^ k₂) • x₁ + (l ^ k₁) • x₂, ?_⟩
      have hv₁ : (l ^ (k₁ + k₂)) • v₁ = ratTensorHom l M ((l ^ k₂) • x₁) := by
        rw [add_comm k₁ k₂, pow_add, mul_smul, h₁, ← map_nsmul (ratTensorHom l M)]
      have hv₂ : (l ^ (k₁ + k₂)) • v₂ = ratTensorHom l M ((l ^ k₁) • x₂) := by
        rw [pow_add, mul_smul, h₂, ← map_nsmul (ratTensorHom l M)]
      rw [smul_add, hv₁, hv₂, ← map_add]
  obtain ⟨hA, hB, hC⟩ :=
    schneider_finiteness_iff_corankZero l hex₁ hex₂ hker hcoker
  exact ⟨hA, hB.trans hC⟩
/-- **Bockstein level-$m$ stabilization under $\mathrm{cd}_l = 2$**: given an exact Bockstein
sequence $H^2(\mathbb{Z}_l(i)) \xrightarrow{\iota_m} H^2(\mu_{l^m}^{\otimes i})
\xrightarrow{\delta_m} H^3(\mathbb{Z}_l(i))$ with $\ker \iota_m = l^m H^2(\mathbb{Z}_l(i))$ and
$H^3(\mathbb{Z}_l(i)) = 0$, $|H^2(\mu_{l^m}^{\otimes i})| = |H^2(\mathbb{Z}_l(i)) / l^m
H^2(\mathbb{Z}_l(i))|$, and whenever $l^m$ annihilates $H^2(\mathbb{Z}_l(i))$, $\iota_m$ is
bijective and $|H^2(\mu_{l^m}^{\otimes i})| = |H^2(\mathbb{Z}_l(i))|$. -/
theorem schneider_bockstein_card_stabilizes (l m : ℕ)
    {H2Zl H2Mod H3Zl : Type*} [AddCommGroup H2Zl] [AddCommGroup H2Mod]
    [AddCommGroup H3Zl] [Subsingleton H3Zl]
    {iotaMod : H2Zl →+ H2Mod} {deltaMod : H2Mod →+ H3Zl}
    (hker : iotaMod.ker = powRange l m H2Zl) (hex : Function.Exact iotaMod deltaMod) :
    Nat.card H2Mod = Nat.card (H2Zl ⧸ powRange l m H2Zl) ∧
      ((∀ x : H2Zl, (l ^ m) • x = 0) →
        Function.Bijective iotaMod ∧ Nat.card H2Mod = Nat.card H2Zl) := by
  have hsurj : Function.Surjective iotaMod := fun u ↦ (hex u).mp (Subsingleton.elim (deltaMod u) 0)
  let eqvQuot : (H2Zl ⧸ iotaMod.ker) ≃+ H2Mod :=
    QuotientAddGroup.quotientKerEquivOfSurjective iotaMod hsurj
  have hcard1 : Nat.card H2Mod = Nat.card (H2Zl ⧸ powRange l m H2Zl) := by
    rw [← hker]
    exact (Nat.card_congr eqvQuot.toEquiv).symm
  refine ⟨hcard1, fun hann ↦ ?_⟩
  obtain ⟨hbot, hcardQ⟩ := natCard_quotient_powRange_of_annihilated hann
  have hinj : Function.Injective iotaMod :=
    (AddMonoidHom.ker_eq_bot_iff iotaMod).mp (hker.trans hbot)
  exact ⟨⟨hinj, hsurj⟩, hcard1.trans hcardQ⟩

end MaximalDivisibleAndBockstein

/-! ### 2. Level-m Pontryagin Character Duality and Inverse-Limit Tate Module Vanishing -/

section PontryaginDualityAndTateModule

/-- Contravariant $(\mathbb{Z}/l^m\mathbb{Z})$-linear Pontryagin dual homomorphism induced by an
additive homomorphism $f : A \to_+ B$. -/
def levelDualMap (l m : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (B →+ ZMod (l ^ m)) →ₗ[ZMod (l ^ m)] (A →+ ZMod (l ^ m)) where
  toFun φ := φ.comp f
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
/-- Pointwise evaluation of `levelDualMap`. -/
@[scoped simp] theorem levelDualMap_apply (l m : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (φ : B →+ ZMod (l ^ m)) (a : A) :
    levelDualMap l m f φ a = φ (f a) := rfl
/-- Surjectivity of $f : A \to_+ B$ implies injectivity of `levelDualMap l m f`. -/
theorem levelDualMap_injective_of_surjective (l m : ℕ) {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] {f : A →+ B} (hf : Function.Surjective f) :
    Function.Injective (levelDualMap l m f) := by
  intro φ₁ φ₂ h
  ext b
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun h a
private theorem exists_zmodPow_character_eq (l m : ℕ) [hp : Fact l.Prime]
    {A : Type*} [AddCommGroup A] (hExp : ∀ a : A, (l ^ m) • a = 0) (χ : CharacterModule A) :
    ∃ φ : A →+ ZMod (l ^ m), (ZMod.toRatAddCircle (l ^ m)).comp φ = χ := by
  have instNeZeroPow : NeZero (l ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hkill : ∀ a : A, (l ^ m) • χ a = 0 := fun a ↦ by rw [← map_nsmul, hExp a, map_zero]
  let liftVal : A → ZMod (l ^ m) := fun a ↦
    (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero (l ^ m) (hkill a)).choose
  have hspec : ∀ a : A, ZMod.toRatAddCircle (l ^ m) (liftVal a) = χ a := fun a ↦
    (ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero (l ^ m) (hkill a)).choose_spec
  refine ⟨{ toFun := liftVal
            map_zero' := ZMod.toRatAddCircle_injective (l ^ m) <| by rw [hspec, map_zero, map_zero]
            map_add' := fun x y ↦ ZMod.toRatAddCircle_injective (l ^ m) <| by
              rw [map_add, hspec, hspec, hspec, map_add] },
    DFunLike.ext _ _ fun a ↦ hspec a⟩
/-- On $l^m$-torsion abelian groups (`(l ^ m) • b = 0`), injectivity of $f : A \to_+ B$ implies
surjectivity of the Pontryagin dual restriction `levelDualMap l m f`. -/
theorem levelDualMap_surjective_of_injective (l m : ℕ) [hp : Fact l.Prime]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f : A →+ B}
    (hf : Function.Injective f) (hExpB : ∀ b : B, (l ^ m) • b = 0) :
    Function.Surjective (levelDualMap l m f) := by
  have instNeZeroPow : NeZero (l ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  intro ψ
  obtain ⟨χB, hχB⟩ := CharacterModule.dual_surjective_of_injective f.toIntLinearMap hf
    ((ZMod.toRatAddCircle (l ^ m)).comp ψ)
  obtain ⟨φ, hφ⟩ := exists_zmodPow_character_eq l m hExpB χB
  refine ⟨φ, DFunLike.ext _ _ fun a ↦ ZMod.toRatAddCircle_injective (l ^ m) ?_⟩
  exact (DFunLike.congr_fun hφ (f a)).trans (DFunLike.congr_fun hχB a)
/-- **Contravariant exactness of level-$m$ Pontryagin duality**: if $A \xrightarrow{f} B
\xrightarrow{g} C$ is exact and $C$ is annihilated by $l^m$, then the dual sequence $(C \to_+
\mathbb{Z}/l^m\mathbb{Z}) \to (B \to_+ \mathbb{Z}/l^m\mathbb{Z}) \to (A \to_+
\mathbb{Z}/l^m\mathbb{Z})$ is exact. -/
theorem levelDualMap_exact (l m : ℕ) [Fact l.Prime] {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (hex : Function.Exact f g)
    (hExpC : ∀ c : C, (l ^ m) • c = 0) :
    Function.Exact (levelDualMap l m g) (levelDualMap l m f) := by
  intro φ
  refine ⟨fun hφ ↦ ?_, fun ⟨ξ, hξ⟩ ↦ ?_⟩
  · have hker : g.ker ≤ φ.ker := fun b hb ↦ by
      obtain ⟨a, rfl⟩ := (hex b).mp hb
      exact DFunLike.congr_fun hφ a
    let barB : (B ⧸ g.ker) →+ ZMod (l ^ m) := QuotientAddGroup.lift g.ker φ hker
    let emb : (B ⧸ g.ker) →+ C :=
      g.range.subtype.comp (QuotientAddGroup.quotientKerEquivRange g).toAddMonoidHom
    have hemb_inj : Function.Injective emb :=
      g.range.subtype_injective.comp (QuotientAddGroup.quotientKerEquivRange g).injective
    obtain ⟨ξ, hξ⟩ := levelDualMap_surjective_of_injective l m hemb_inj hExpC barB
    exact ⟨ξ, DFunLike.ext _ _ fun b ↦ DFunLike.congr_fun hξ (QuotientAddGroup.mk b)⟩
  · ext a
    rw [← hξ, levelDualMap_apply, levelDualMap_apply, (hex (f a)).mpr ⟨a, rfl⟩, map_zero,
      AddMonoidHom.zero_apply]
/-- Cardinality preservation of level-$m$ Pontryagin duality: for any $l^m$-torsion abelian group
$A$, `Nat.card (A →+ ZMod (l ^ m)) = Nat.card A`. -/
theorem natCard_levelDual_eq (l m : ℕ) [hp : Fact l.Prime] (A : Type*) [AddCommGroup A]
    (hExp : ∀ a : A, (l ^ m) • a = 0) :
    Nat.card (A →+ ZMod (l ^ m)) = Nat.card A := by
  have instNeZeroPow : NeZero (l ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  let toChar : (A →+ ZMod (l ^ m)) →+ CharacterModule A :=
    { toFun := fun φ ↦ (ZMod.toRatAddCircle (l ^ m)).comp φ
      map_zero' := DFunLike.ext _ _ fun _ ↦ map_zero (ZMod.toRatAddCircle (l ^ m))
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ map_add (ZMod.toRatAddCircle (l ^ m)) _ _ }
  have hbij : Function.Bijective toChar :=
    ⟨fun φ₁ φ₂ h ↦ DFunLike.ext _ _ fun a ↦
        ZMod.toRatAddCircle_injective (l ^ m) (DFunLike.congr_fun h a),
     fun χ ↦ exists_zmodPow_character_eq l m hExp χ⟩
  exact (Nat.card_congr (AddEquiv.ofBijective toChar hbij).toEquiv).trans
    (TauCeti.natCard_characterModule A)
/-- Canonical Pontryagin double-duality evaluation $A \to_+ ((A \to_+ \mathbb{Z}/l^m\mathbb{Z})
\to_+ \mathbb{Z}/l^m\mathbb{Z})$ given by $a \mapsto (\varphi \mapsto \varphi(a))$. -/
def levelBidualEval (l m : ℕ) (A : Type*) [AddCommGroup A] :
    A →+ ((A →+ ZMod (l ^ m)) →+ ZMod (l ^ m)) where
  toFun a := { toFun := fun φ ↦ φ a, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  map_zero' := DFunLike.ext _ _ fun φ ↦ map_zero φ
  map_add' a₁ a₂ := DFunLike.ext _ _ fun φ ↦ map_add φ a₁ a₂
/-- Pointwise evaluation of `levelBidualEval`. -/
@[scoped simp] theorem levelBidualEval_apply (l m : ℕ) {A : Type*} [AddCommGroup A]
    (a : A) (φ : A →+ ZMod (l ^ m)) :
    levelBidualEval l m A a φ = φ a := rfl
/-- Characters into $\mathbb{Z}/l^m\mathbb{Z}$ separate points of any $l^m$-torsion abelian group:
`levelBidualEval l m A` is injective. -/
theorem levelBidualEval_injective (l m : ℕ) [hp : Fact l.Prime] {A : Type*} [AddCommGroup A]
    (hExp : ∀ a : A, (l ^ m) • a = 0) :
    Function.Injective (levelBidualEval l m A) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha_ne
  have hfin : IsOfFinAddOrder a :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨l ^ m, pow_pos hp.out.pos m, hExp a⟩
  obtain ⟨χ, hχ⟩ := TauCeti.CharacterModule.exists_apply_eq_inv_addOrderOf a
  obtain ⟨φ, hφ⟩ := exists_zmodPow_character_eq l m hExp χ
  have hχa : ZMod.toRatAddCircle (l ^ m) (φ a) = χ a := DFunLike.congr_fun hφ a
  have hφa : φ a = 0 := DFunLike.congr_fun ha φ
  have hχ0 : χ a = 0 := by rw [← hχa, hφa, map_zero]
  have h1 := AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := addOrderOf a)
    hfin.addOrderOf_pos
  rw [← hχ, hχ0, addOrderOf_zero] at h1
  have h1a := addOrderOf_nsmul_eq_zero a
  rw [h1.symm, one_smul] at h1a
  exact ha_ne h1a
/-- On any finite $l^m$-torsion abelian group $A$, `levelBidualEval l m A` is bijective. -/
theorem levelBidualEval_bijective (l m : ℕ) [hp : Fact l.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hExp : ∀ a : A, (l ^ m) • a = 0) :
    Function.Bijective (levelBidualEval l m A) := by
  have instNeZeroPow : NeZero (l ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hinj := levelBidualEval_injective l m hExp
  have hExpDual : ∀ φ : A →+ ZMod (l ^ m), (l ^ m) • φ = 0 := fun φ ↦ by
    ext a
    rw [AddMonoidHom.nsmul_apply, ← map_nsmul, hExp a, map_zero, AddMonoidHom.zero_apply]
  have hcard1 := natCard_levelDual_eq l m A hExp
  have hcard2 := natCard_levelDual_eq l m (A →+ ZMod (l ^ m)) hExpDual
  have hcard_eq : Nat.card A = Nat.card ((A →+ ZMod (l ^ m)) →+ ZMod (l ^ m)) :=
    (hcard2.trans hcard1).symm
  have hfinBidual : Finite ((A →+ ZMod (l ^ m)) →+ ZMod (l ^ m)) :=
    Nat.finite_of_card_ne_zero (hcard_eq ▸ Nat.card_pos.ne')
  let instFinA : Fintype A := Fintype.ofFinite A
  let instFinB : Fintype ((A →+ ZMod (l ^ m)) →+ ZMod (l ^ m)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
  exact (Fintype.bijective_iff_injective_and_card (levelBidualEval l m A)).mpr ⟨hinj, hcard_eq⟩
/-- Canonical Pontryagin biduality additive equivalence $A \simeq_+ ((A \to_+
\mathbb{Z}/l^m\mathbb{Z}) \to_+ \mathbb{Z}/l^m\mathbb{Z})$ for finite $l^m$-torsion groups. -/
noncomputable def levelBidualEquiv (l m : ℕ) [Fact l.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hExp : ∀ a : A, (l ^ m) • a = 0) :
    A ≃+ ((A →+ ZMod (l ^ m)) →+ ZMod (l ^ m)) :=
  AddEquiv.ofBijective (levelBidualEval l m A) (levelBidualEval_bijective l m A hExp)
/-- Bijectivity and cardinality identity of `levelBidualEquiv`. -/
theorem levelBidualEquiv_bijective (l m : ℕ) [Fact l.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hExp : ∀ a : A, (l ^ m) • a = 0) :
    Function.Bijective (levelBidualEquiv l m A hExp) ∧
      Nat.card ((A →+ ZMod (l ^ m)) →+ ZMod (l ^ m)) = Nat.card A :=
  ⟨(levelBidualEquiv l m A hExp).bijective,
   (Nat.card_congr (levelBidualEquiv l m A hExp).toEquiv).symm⟩
/-- For any abelian group $A$ of corank zero, its inverse-limit $l$-adic Tate module
$\varprojlim_m A[l^m]$ (`TauCeti.TateModule l A`) is subsingleton. -/
theorem subsingleton_tateModule_of_corankZero (l : ℕ) {A : Type*} [AddCommGroup A]
    (hcor : HasCorankZero l A) :
    Subsingleton (TauCeti.TateModule l A) := by
  refine subsingleton_of_forall_eq 0 fun t ↦ ?_
  let f : ℕ → A := fun m ↦ (TauCeti.TateModule.proj m t : A)
  have hf : ∀ m : ℕ, l • f (m + 1) = f m := fun m ↦ by
    have hsucc := congrArg Subtype.val (TauCeti.TateModule.proj_succ t m)
    rwa [TauCeti.tateModuleTransition_apply] at hsucc
  have hf0 : f = 0 := (hasCorankZero_iff_forall_thread_eq_zero l A).mp hcor f hf
  refine TauCeti.TateModule.ext fun m ↦ Subtype.ext ?_
  rw [map_zero, ZeroMemClass.coe_zero]
  exact congrFun hf0 m
/-- **Pontryagin--Tate corank-zero equivalence on discrete $l$-primary groups**: for any $l \in
\mathbb{N}$ and additive $l$-group $A$, corank zero is equivalent to vanishing of $\varprojlim_m
A[l^m]$ and to vanishing of every $l$-divisible thread in $A$. -/
theorem corankZero_iff_subsingleton_tateModule (l : ℕ)
    {A : Type*} [AddCommGroup A] (hP : IsAddPGroup l A) :
    (HasCorankZero l A ↔ Subsingleton (TauCeti.TateModule l A)) ∧
      (Subsingleton (TauCeti.TateModule l A) ↔
        ∀ f : ℕ → A, (∀ m : ℕ, l • f (m + 1) = f m) → f = 0) := by
  classical
  have h1 : HasCorankZero l A ↔ Subsingleton (TauCeti.TateModule l A) := by
    refine ⟨subsingleton_tateModule_of_corankZero l, fun hsub ↦ ?_⟩
    rw [HasCorankZero, eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_bot]
    by_contra hx_ne
    let k₀ : ℕ := Nat.find (hP x)
    have hk₀_spec : (l ^ k₀) • x = 0 := Nat.find_spec (hP x)
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun hz ↦
      hx_ne (by simpa only [hz, pow_zero, one_smul] using hk₀_spec)
    let r : ℕ := k₀ - 1
    let b₀ : A := (l ^ r) • x
    have hb₀_mem : b₀ ∈ maxDivisibleSubgroup l A := (maxDivisibleSubgroup l A).nsmul_mem hx (l ^ r)
    have hb₀_ne : b₀ ≠ 0 := Nat.find_min (hP x) (by omega : r < k₀)
    have hlb₀ : l • b₀ = 0 := by
      change l • ((l ^ r) • x) = 0
      rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hk₀_pos, hk₀_spec]
    have hdiv := isDivisibleSubgroup_maxDivisibleSubgroup l A
    have hex_step : ∀ u : maxDivisibleSubgroup l A,
        ∃ v : maxDivisibleSubgroup l A, l • v.1 = u.1 := fun u ↦
      let ⟨y, hy, hly⟩ := hdiv u.1 u.2
      ⟨⟨y, hy⟩, hly⟩
    let step : maxDivisibleSubgroup l A → maxDivisibleSubgroup l A := fun u ↦ (hex_step u).choose
    let g : ℕ → maxDivisibleSubgroup l A
      | 0 => 0
      | m + 1 => Nat.rec ⟨b₀, hb₀_mem⟩ (fun _ u ↦ step u) m
    have hg_compat : ∀ m : ℕ, l • (g (m + 1)).1 = (g m).1
      | 0 => hlb₀
      | m' + 1 => (hex_step (g (m' + 1))).choose_spec
    have hg_tors : ∀ m : ℕ, (l ^ m) • (g m).1 = 0 := fun m ↦ by
      induction m with
      | zero =>
        rw [pow_zero, one_smul]
        rfl
      | succ m' ih => rw [pow_succ, mul_smul, hg_compat m', ih]
    let t : TauCeti.TateModule l A := TauCeti.TateModule.mk
      (fun m ↦ ⟨(g m).1, AddSubgroup.torsionBy.nsmul_iff.mpr (hg_tors m)⟩)
      (fun m ↦ Subtype.ext ((TauCeti.tateModuleTransition_apply l A m _).trans (hg_compat m)))
    have hproj1 : (TauCeti.TateModule.proj 1 t : A) = 0 := by
      rw [Subsingleton.elim t 0, map_zero, ZeroMemClass.coe_zero]
    exact hb₀_ne ((congrArg Subtype.val (TauCeti.TateModule.proj_mk _ _ 1)).symm.trans hproj1)
  exact ⟨h1, h1.symm.trans (hasCorankZero_iff_forall_thread_eq_zero l A)⟩

end PontryaginDualityAndTateModule

/-! ### 3. Bézout Primary Splitting and Soulé--Schneider Finite Order Formula -/

section BezoutPrimaryAndSouleChern

/-- The prime-to-$l$ torsion subgroup $A\{l'\} = \{x \in A \mid \exists d > 0,\ \gcd(l, d) = 1
\wedge d \cdot x = 0\}$ of an additive commutative group $A$. -/
def primeToSubgroup (l : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | ∃ d : ℕ, 0 < d ∧ Nat.Coprime l d ∧ d • x = 0}
  zero_mem' := ⟨1, Nat.one_pos, Nat.coprime_one_right l, one_smul ℕ (0 : A)⟩
  add_mem' := by
    rintro x₁ x₂ ⟨d₁, hd₁_pos, hc₁, hx₁⟩ ⟨d₂, hd₂_pos, hc₂, hx₂⟩
    refine ⟨d₁ * d₂, Nat.mul_pos hd₁_pos hd₂_pos, hc₁.mul_right hc₂, ?_⟩
    rw [smul_add, mul_comm d₁ d₂, mul_smul, hx₁, smul_zero, mul_comm d₂ d₁, mul_smul, hx₂,
      smul_zero, add_zero]
  neg_mem' := by
    rintro x ⟨d, hd_pos, hc, hx⟩
    exact ⟨d, hd_pos, hc, by rw [smul_neg, hx, neg_zero]⟩
/-- Membership characterization of `primeToSubgroup`. -/
@[scoped simp] theorem mem_primeToSubgroup_iff {l : ℕ} {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ primeToSubgroup l A ↔ ∃ d : ℕ, 0 < d ∧ Nat.Coprime l d ∧ d • x = 0 := Iff.rfl
/-- For any finite abelian group $K$ and prime $l$, the cardinality of `primeToSubgroup l K` is
coprime to $l$. -/
theorem natCard_primeToSubgroup_coprime (l : ℕ) [hp : Fact l.Prime]
    (KEven : Type*) [AddCommGroup KEven] [Finite KEven] :
    Nat.Coprime l (Nat.card (primeToSubgroup l KEven)) := by
  refine hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  let instFin : Fintype (primeToSubgroup l KEven) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨y, hy_ord⟩ := exists_prime_addOrderOf_dvd_card l hdvd
  obtain ⟨d, _, hcop, hdy⟩ := y.2
  have hdy_sub : d • y = 0 := Subtype.ext hdy
  have hdvd_d : l ∣ d := hy_ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdy_sub
  exact (hp.out.coprime_iff_not_dvd.mp hcop) hdvd_d
/-- Explicit Bézout additive equivalence decomposing any finite abelian group $K$ into its
$l$-primary component $K[l^\infty]$ and prime-to-$l$ subgroup $K\{l'\}$. -/
noncomputable def bezoutPrimaryEquiv (l : ℕ) [hp : Fact l.Prime]
    (KEven : Type*) [AddCommGroup KEven] [Finite KEven] :
    KEven ≃+ AddCommGroup.primaryComponent KEven l × primeToSubgroup l KEven := by
  let sumHom : AddCommGroup.primaryComponent KEven l × primeToSubgroup l KEven →+ KEven :=
    { toFun := fun q ↦ q.1.1 + q.2.1
      map_zero' := add_zero 0
      map_add' := fun q₁ q₂ ↦ (add_add_add_comm q₁.1.1 q₁.2.1 q₂.1.1 q₂.2.1).symm }
  refine (AddEquiv.ofBijective sumHom ⟨?_, ?_⟩).symm
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have hsub : (a₁ - a₂) + (b₁ - b₂) = 0 :=
      (sub_add_sub_comm a₁ a₂ b₁ b₂).trans (sub_eq_zero.mpr heq)
    obtain ⟨k, hk⟩ := (AddCommGroup.primaryComponent KEven l).sub_mem ha₁ ha₂
    obtain ⟨d, _, hcop, hd⟩ := (primeToSubgroup l KEven).sub_mem hb₁ hb₂
    have hda : d • (a₁ - a₂) = 0 := by
      have heq_neg : a₁ - a₂ = -(b₁ - b₂) := eq_neg_of_add_eq_zero_left hsub
      rw [heq_neg, smul_neg, hd, neg_zero]
    have hiscop : IsCoprime ((l ^ k : ℕ) : ℤ) (d : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast (hcop.pow_left k)
    obtain ⟨u, v, huv⟩ := hiscop
    have ha0 : a₁ - a₂ = 0 := by
      calc a₁ - a₂ = (1 : ℤ) • (a₁ - a₂) := (one_zsmul _).symm
        _ = (u * (l ^ k : ℕ) + v * d) • (a₁ - a₂) := by rw [huv]
        _ = u • ((l ^ k) • (a₁ - a₂)) + v • (d • (a₁ - a₂)) := by
          rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
        _ = 0 := by rw [hk, hda, smul_zero, smul_zero, add_zero]
    have hb0 : b₁ - b₂ = 0 := by
      rw [ha0, zero_add] at hsub
      exact hsub
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha0)) (Subtype.ext (sub_eq_zero.mp hb0))
  · intro x
    have hfin : IsOfFinAddOrder x := isOfFinAddOrder_of_finite x
    obtain ⟨k, d, hndvd, hord⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd hfin.addOrderOf_pos.ne' l hp.out.ne_one
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
      hfin.addOrderOf_pos.ne' (by rw [hord, hd0, mul_zero])
    have hcop : Nat.Coprime l d := hp.out.coprime_iff_not_dvd.mpr hndvd
    have hiscop : IsCoprime ((l ^ k : ℕ) : ℤ) (d : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast (hcop.pow_left k)
    obtain ⟨u, v, huv⟩ := hiscop
    have kill : ((l ^ k * d : ℕ) : ℤ) • x = 0 := by
      rw [natCast_zsmul, ← hord]
      exact addOrderOf_nsmul_eq_zero x
    let xP : KEven := (v * (d : ℤ)) • x
    let xQ : KEven := (u * (l ^ k : ℕ)) • x
    have hxP : xP ∈ AddCommGroup.primaryComponent KEven l := by
      refine AddCommGroup.mem_primaryComponent.mpr ⟨k, ?_⟩
      change (l ^ k) • ((v * (d : ℤ)) • x) = 0
      have hmulP : ((l ^ k : ℕ) : ℤ) * (v * d) = v * ((l ^ k * d : ℕ) : ℤ) := by
        push_cast
        ring
      rw [← natCast_zsmul, smul_smul, hmulP, mul_zsmul, kill, smul_zero]
    have hxQ : xQ ∈ primeToSubgroup l KEven := by
      refine ⟨d, hd_pos, hcop, ?_⟩
      change d • ((u * (l ^ k : ℕ)) • x) = 0
      have hmulQ : (d : ℤ) * (u * (l ^ k : ℕ)) = u * ((l ^ k * d : ℕ) : ℤ) := by
        push_cast
        ring
      rw [← natCast_zsmul, smul_smul, hmulQ, mul_zsmul, kill, smul_zero]
    refine ⟨(⟨xP, hxP⟩, ⟨xQ, hxQ⟩), ?_⟩
    change (v * (d : ℤ)) • x + (u * (l ^ k : ℕ)) • x = x
    rw [add_comm, ← add_zsmul, huv, one_zsmul]
/-- Bijectivity and multiplicative order factorization of `bezoutPrimaryEquiv`, together with
exact evaluation $|K[l^\infty]| = l^{v_l(|K|)}$. -/
theorem bezoutPrimaryEquiv_card_primary (l : ℕ) [hp : Fact l.Prime]
    (KEven : Type*) [AddCommGroup KEven] [Finite KEven] :
    Function.Bijective (bezoutPrimaryEquiv l KEven) ∧
      Nat.card KEven =
        Nat.card (AddCommGroup.primaryComponent KEven l) * Nat.card (primeToSubgroup l KEven) ∧
      Nat.card (AddCommGroup.primaryComponent KEven l) = l ^ padicValNat l (Nat.card KEven) := by
  have hcardProd : Nat.card KEven =
      Nat.card (AddCommGroup.primaryComponent KEven l) * Nat.card (primeToSubgroup l KEven) :=
    (Nat.card_congr (bezoutPrimaryEquiv l KEven).toEquiv).trans (Nat.card_prod _ _)
  have hP : IsAddPGroup l (AddCommGroup.primaryComponent KEven l) := fun y ↦
    let ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp y.2
    ⟨k, Subtype.ext hk⟩
  obtain ⟨r, hr⟩ := IsAddPGroup.iff_card.mp hP
  have hcop := natCard_primeToSubgroup_coprime l KEven
  have hndvd : ¬ l ∣ Nat.card (primeToSubgroup l KEven) :=
    hp.out.coprime_iff_not_dvd.mp hcop
  have hm_ne : Nat.card (primeToSubgroup l KEven) ≠ 0 := Nat.card_pos.ne'
  have hmult0 : multiplicity l (Nat.card (primeToSubgroup l KEven)) = 0 := by
    rw [← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_not_dvd hndvd]
  refine ⟨(bezoutPrimaryEquiv l KEven).bijective, hcardProd, ?_⟩
  rw [hcardProd, hr, Nat.padicValNat_def,
    multiplicity_base_pow_mul hp.out.one_lt hm_ne r, hmult0, zero_add]
/-- Canonical Soulé $l$-adic Chern domain equivalence $\mathbb{Z}_l \otimes_{\mathbb{Z}} K
\simeq_+ K[l^\infty]$ for any finite abelian group $K$. -/
noncomputable def padicChernSource (l : ℕ) [Fact l.Prime]
    (KEven : Type*) [AddCommGroup KEven] [Finite KEven] :
    (ℤ_[l] ⊗[ℤ] KEven) ≃+ AddCommGroup.primaryComponent KEven l :=
  (TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor l KEven
    AddMonoid.ExponentExists.of_finite).symm
/-- For any finite abelian group $K$ and prime $l$, $\mathbb{Z}_l \otimes_{\mathbb{Z}} K$ is
finite of exact cardinality $l^{v_l(|K|)}$. -/
theorem padicChernSource_bijective_and_card (l : ℕ) [Fact l.Prime]
    (KEven : Type*) [AddCommGroup KEven] [Finite KEven] :
    Function.Bijective (padicChernSource l KEven) ∧
      Finite (ℤ_[l] ⊗[ℤ] KEven) ∧
      Nat.card (ℤ_[l] ⊗[ℤ] KEven) = l ^ padicValNat l (Nat.card KEven) := by
  have hfin : Finite (ℤ_[l] ⊗[ℤ] KEven) :=
    Finite.of_equiv _ (padicChernSource l KEven).symm.toEquiv
  obtain ⟨_, _, hcardP⟩ := bezoutPrimaryEquiv_card_primary l KEven
  refine ⟨(padicChernSource l KEven).bijective, hfin, ?_⟩
  exact (Nat.card_congr (padicChernSource l KEven).toEquiv).trans hcardP

end BezoutPrimaryAndSouleChern

/-! ### 4. Ground Evaluations and Three Sharpness Obstructions -/

section GroundRealizationsAndSharpness

/-- Closed $3$-adic Chern source isomorphism for the Gauss tame kernel $K_2(\mathbb{Z}) \simeq
\mathbb{Z}/2\mathbb{Z}$ at the odd prime $l = 3$. -/
noncomputable def gaussTameThree :
    (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] ZMod 2) ≃+ AddCommGroup.primaryComponent (ZMod 2) 3 :=
  @padicChernSource 3 ⟨by decide⟩ (ZMod 2) _ _
/-- Closed $5$-adic Chern source isomorphism for the Gauss tame kernel $K_2(\mathbb{Z}) \simeq
\mathbb{Z}/2\mathbb{Z}$ at the odd prime $l = 5$. -/
noncomputable def gaussTameFive :
    (@PadicInt 5 ⟨by decide⟩ ⊗[ℤ] ZMod 2) ≃+ AddCommGroup.primaryComponent (ZMod 2) 5 :=
  @padicChernSource 5 ⟨by decide⟩ (ZMod 2) _ _
/-- Closed $7$-adic Chern source isomorphism for the Gauss tame kernel $K_2(\mathbb{Z}) \simeq
\mathbb{Z}/2\mathbb{Z}$ at the odd prime $l = 7$. -/
noncomputable def gaussTameSeven :
    (@PadicInt 7 ⟨by decide⟩ ⊗[ℤ] ZMod 2) ≃+ AddCommGroup.primaryComponent (ZMod 2) 7 :=
  @padicChernSource 7 ⟨by decide⟩ (ZMod 2) _ _
private theorem padicChern_zmod_two_eval (l : ℕ) [Fact l.Prime] (hndvd : ¬ l ∣ 2) :
    Function.Bijective (padicChernSource l (ZMod 2)) ∧
      Nat.card (ℤ_[l] ⊗[ℤ] ZMod 2) = 1 ∧
      Subsingleton (ℤ_[l] ⊗[ℤ] ZMod 2) := by
  obtain ⟨hbij, hfin, hcard⟩ := padicChernSource_bijective_and_card l (ZMod 2)
  have hc1 : Nat.card (ℤ_[l] ⊗[ℤ] ZMod 2) = 1 := by
    rw [hcard, Nat.card_zmod, Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv,
      Nat.maxPowDvdDiv_of_not_dvd hndvd, pow_zero]
  exact ⟨hbij, hc1, Finite.card_le_one_iff_subsingleton.mp (by omega)⟩
/-- Ground evaluation for $K_2(\mathbb{Z}) \simeq \mathbb{Z}/2\mathbb{Z}$ at $l = 3$:
$|\mathbb{Z}_3 \otimes_{\mathbb{Z}} (\mathbb{Z}/2\mathbb{Z})| = 1$ and the group is subsingleton.
-/
theorem gaussTameThree_bijective_and_card :
    Function.Bijective gaussTameThree ∧
      Nat.card (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] ZMod 2) = 1 ∧
      Subsingleton (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] ZMod 2) :=
  @padicChern_zmod_two_eval 3 ⟨by decide⟩ (by decide)
/-- Ground evaluation for $K_2(\mathbb{Z}) \simeq \mathbb{Z}/2\mathbb{Z}$ at $l = 5$:
$|\mathbb{Z}_5 \otimes_{\mathbb{Z}} (\mathbb{Z}/2\mathbb{Z})| = 1$ and the group is subsingleton.
-/
theorem gaussTameFive_bijective_and_card :
    Function.Bijective gaussTameFive ∧
      Nat.card (@PadicInt 5 ⟨by decide⟩ ⊗[ℤ] ZMod 2) = 1 ∧
      Subsingleton (@PadicInt 5 ⟨by decide⟩ ⊗[ℤ] ZMod 2) :=
  @padicChern_zmod_two_eval 5 ⟨by decide⟩ (by decide)
/-- Ground evaluation for $K_2(\mathbb{Z}) \simeq \mathbb{Z}/2\mathbb{Z}$ at $l = 7$:
$|\mathbb{Z}_7 \otimes_{\mathbb{Z}} (\mathbb{Z}/2\mathbb{Z})| = 1$ and the group is subsingleton.
-/
theorem gaussTameSeven_bijective_and_card :
    Function.Bijective gaussTameSeven ∧
      Nat.card (@PadicInt 7 ⟨by decide⟩ ⊗[ℤ] ZMod 2) = 1 ∧
      Subsingleton (@PadicInt 7 ⟨by decide⟩ ⊗[ℤ] ZMod 2) :=
  @padicChern_zmod_two_eval 7 ⟨by decide⟩ (by decide)
/-- Closed $3$-adic Chern source isomorphism on the $3$-irregular even $K$-group realization
$\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ of order $36 = 3^2 \cdot 4$. -/
noncomputable def irregularTameThree :
    (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] (ZMod 9 × ZMod 4)) ≃+
      AddCommGroup.primaryComponent (ZMod 9 × ZMod 4) 3 :=
  @padicChernSource 3 ⟨by decide⟩ (ZMod 9 × ZMod 4) _ _
/-- Ground evaluation on $\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ at $l = 3$: exact
$3$-primary order $9$, corank zero on $\mathbb{Z}/9\mathbb{Z}$, and vanishing inverse-limit Tate
module $\varprojlim_m (\mathbb{Z}/9\mathbb{Z})[3^m] = 0$. -/
theorem irregularTameThree_bijective_and_card :
    Function.Bijective irregularTameThree ∧
      Nat.card (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] (ZMod 9 × ZMod 4)) = 9 ∧
      HasCorankZero 3 (ZMod 9) ∧
      Subsingleton (TauCeti.TateModule 3 (ZMod 9)) := by
  let instFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hbij, _, hcard⟩ := padicChernSource_bijective_and_card 3 (ZMod 9 × ZMod 4)
  have hc9 : Nat.card (ℤ_[3] ⊗[ℤ] (ZMod 9 × ZMod 4)) = 9 := by
    rw [hcard, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.padicValNat_def]
    have h36 : (9 * 4 : ℕ) = 3 ^ 2 * 4 := by norm_num
    have h0 : multiplicity 3 4 = 0 := by
      rw [← Nat.fst_maxPowDvdDiv, Nat.maxPowDvdDiv_of_not_dvd (by decide)]
    rw [h36, multiplicity_base_pow_mul (by decide) (by decide) 2, h0, zero_add]
    norm_num
  have hcor : HasCorankZero 3 (ZMod 9) :=
    hasCorankZero_of_pow_annihilated (m := 2) (by decide : ∀ x : ZMod 9, (3 ^ 2) • x = 0)
  exact ⟨hbij, hc9, hcor, subsingleton_tateModule_of_corankZero 3 hcor⟩
/-- Stabilization of Bockstein coinvariant quotients on $\mathbb{Z}/9\mathbb{Z}$: level $m = 1$
has order $3$, while every level $m \ge 2$ stabilizes at $9$. -/
theorem irregular_three_bockstein_stabilizes :
    Nat.card (ZMod 9 ⧸ powRange 3 1 (ZMod 9)) = 3 ∧
      ∀ m : ℕ, 2 ≤ m → Nat.card (ZMod 9 ⧸ powRange 3 m (ZMod 9)) = 9 := by
  have hmod1 : Nat.card (ZMod 9 ⧸ powRange 3 1 (ZMod 9)) = 3 := by
    let red3 : (ZMod 9 →+ ZMod 3) := (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom
    have hsurj : Function.Surjective red3 := ZMod.castHom_surjective (by decide : 3 ∣ 9)
    have hker_iff : ∀ x : ZMod 9,
        ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) x = 0 ↔ ∃ y : ZMod 9, 3 • y = x := by decide
    have hker : red3.ker = powRange 3 1 (ZMod 9) := AddSubgroup.ext fun x ↦ by
      rw [AddMonoidHom.mem_ker, mem_powRange_iff, pow_one]
      exact hker_iff x
    exact hker ▸
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective red3 hsurj).toEquiv).trans
        (Nat.card_zmod 3)
  refine ⟨hmod1, fun m hm ↦ ?_⟩
  have hann : ∀ x : ZMod 9, (3 ^ m) • x = 0 := fun x ↦ by
    have h9 : ∀ z : ZMod 9, (3 ^ 2) • z = 0 := by decide
    rw [← Nat.sub_add_cancel hm, pow_add, mul_smul, h9 x, smul_zero]
  exact (natCard_quotient_powRange_of_annihilated hann).2.trans (Nat.card_zmod 9)
/-- Closed $3$-adic Chern source isomorphism for $K_4(\mathbb{Z}) = 0$ ($i = 3$). -/
noncomputable def rognesFourThree :
    (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] (⊥ : AddSubgroup ℤ)) ≃+
      AddCommGroup.primaryComponent (⊥ : AddSubgroup ℤ) 3 :=
  @padicChernSource 3 ⟨by decide⟩ (⊥ : AddSubgroup ℤ) _ _
/-- Ground evaluation for $K_4(\mathbb{Z}) = 0$ at $l = 3$: exact order $1$ and corank zero. -/
theorem rognesFourThree_bijective_and_card :
    Function.Bijective rognesFourThree ∧
      Nat.card (@PadicInt 3 ⟨by decide⟩ ⊗[ℤ] (⊥ : AddSubgroup ℤ)) = 1 ∧
      HasCorankZero 3 (⊥ : AddSubgroup ℤ) := by
  let instFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hbij, _, hcard⟩ := padicChernSource_bijective_and_card 3 (⊥ : AddSubgroup ℤ)
  have hc1 : Nat.card (ℤ_[3] ⊗[ℤ] (⊥ : AddSubgroup ℤ)) = 1 := by
    rw [hcard, Nat.card_unique, Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv,
      Nat.maxPowDvdDiv_one_right, pow_zero]
  exact ⟨hbij, hc1, hasCorankZero_of_subsingleton 3 (⊥ : AddSubgroup ℤ)⟩
/-- **Sharpness obstruction (i.a) — Unbounded coinvariant quotients on $\mathbb{Z}_3$**: for every
$m \in \mathbb{N}$, $|\mathbb{Z}_3 / 3^m \mathbb{Z}_3| = 3^m$, which is at least $3$ when $m \ge 1$.
-/
theorem padicInt_three_quotient_unbounded (m : ℕ) :
    Nat.card (@PadicInt 3 ⟨by decide⟩ ⧸ powRange 3 m (@PadicInt 3 ⟨by decide⟩)) = 3 ^ m ∧
      (1 ≤ m →
        3 ≤ Nat.card (@PadicInt 3 ⟨by decide⟩ ⧸ powRange 3 m (@PadicInt 3 ⟨by decide⟩))) := by
  let instFact3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let toMod : ℤ_[3] →+ ZMod (3 ^ m) := (PadicInt.toZModPow m).toAddMonoidHom
  have hsurj : Function.Surjective toMod := fun a ↦ ⟨(a.val : ℤ_[3]), by
    change PadicInt.toZModPow m (a.val : ℤ_[3]) = a
    rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hker : toMod.ker = powRange 3 m ℤ_[3] := AddSubgroup.ext fun x ↦ by
    rw [AddMonoidHom.mem_ker, mem_powRange_iff]
    change x ∈ RingHom.ker (PadicInt.toZModPow m) ↔ ∃ y : ℤ_[3], (3 ^ m) • y = x
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [← Nat.cast_smul_eq_nsmul ℤ_[3], Nat.cast_pow, smul_eq_mul, hy]⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by rw [← hy, ← Nat.cast_smul_eq_nsmul ℤ_[3], Nat.cast_pow, smul_eq_mul]⟩⟩
  have hcard : Nat.card (ℤ_[3] ⧸ powRange 3 m ℤ_[3]) = 3 ^ m := hker ▸
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective toMod hsurj).toEquiv).trans
      (Nat.card_zmod (3 ^ m))
  exact ⟨hcard, fun hm ↦ hcard.symm ▸ (pow_one 3 ▸ Nat.pow_le_pow_right (by decide) hm)⟩
/-- Canonical $3$-divisible Prüfer thread $m \mapsto [1 / 3^m] \in
(\mathbb{Q}/\mathbb{Z})[3^\infty]$ modeling the divisible quotient $\mathbb{Q}_3 / \mathbb{Z}_3$. -/
noncomputable def pruferThreeThread (m : ℕ) :
    AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) 3 :=
  ⟨((1 / (3 ^ m : ℚ) : ℚ) : AddCircle (1 : ℚ)),
   AddCommGroup.mem_primaryComponent.mpr ⟨m, by
     rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
       mul_one_div_cancel (pow_ne_zero m (by norm_num)), AddCircle.coe_period]⟩⟩
/-- Compatibility $3 \cdot u_{m+1} = u_m$ and additive order $3^m$ of `pruferThreeThread`. -/
theorem pruferThreeThread_compat_and_order (m : ℕ) :
    3 • pruferThreeThread (m + 1) = pruferThreeThread m ∧
      addOrderOf (pruferThreeThread m) = 3 ^ m := by
  have hcompat : 3 • pruferThreeThread (m + 1) = pruferThreeThread m := Subtype.ext <| by
    change 3 • (((1 / (3 ^ (m + 1) : ℚ) : ℚ) : AddCircle (1 : ℚ))) =
      ((1 / (3 ^ m : ℚ) : ℚ) : AddCircle (1 : ℚ))
    rw [← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul, Nat.cast_ofNat, pow_succ']
    field_simp
  have hord : addOrderOf (pruferThreeThread m) = 3 ^ m := by
    rw [← AddSubgroup.addOrderOf_coe (pruferThreeThread m)]
    change addOrderOf (((1 / (3 ^ m : ℚ) : ℚ) : AddCircle (1 : ℚ))) = 3 ^ m
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := 3 ^ m) (pow_pos (by decide) m)
  exact ⟨hcompat, hord⟩
/-- **Sharpness obstruction (i.b) — Failure of corank zero and nontriviality of the Tate module**
for $(\mathbb{Q}/\mathbb{Z})[3^\infty] \simeq \mathbb{Q}_3/\mathbb{Z}_3$. -/
theorem not_hasCorankZero_prufer_three :
    ¬ HasCorankZero 3 (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) 3) ∧
      Nontrivial (TauCeti.TateModule 3 (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) 3)) := by
  have hne1 : pruferThreeThread 1 ≠ 0 := fun h0 ↦ by
    have hord := (pruferThreeThread_compat_and_order 1).2
    rw [h0, addOrderOf_zero] at hord
    omega
  have hnotCor : ¬ HasCorankZero 3 (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) 3) :=
    fun hcor ↦ hne1 (congrFun ((hasCorankZero_iff_forall_thread_eq_zero 3 _).mp hcor
      pruferThreeThread fun m ↦ (pruferThreeThread_compat_and_order m).1) 1)
  let t : TauCeti.TateModule 3 (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) 3) :=
    TauCeti.TateModule.mk
      (fun m ↦ ⟨pruferThreeThread m, AddSubgroup.torsionBy.nsmul_iff.mpr
        ((pruferThreeThread_compat_and_order m).2 ▸ addOrderOf_nsmul_eq_zero _)⟩)
      (fun m ↦ Subtype.ext ((TauCeti.tateModuleTransition_apply 3 _ m _).trans
        (pruferThreeThread_compat_and_order m).1))
  refine ⟨hnotCor, ⟨⟨t, 0, fun ht0 ↦ hne1 ?_⟩⟩⟩
  have hproj1 : (TauCeti.TateModule.proj 1 t).1 = 0 := by
    rw [ht0, map_zero, ZeroMemClass.coe_zero]
  exact (congrArg Subtype.val (TauCeti.TateModule.proj_mk _ _ 1)).symm.trans hproj1
/-- Level-$m$ two-place Hasse--Brauer invariant sum $(\mathbb{Z}/l^m\mathbb{Z})^2 \to_+
\mathbb{Z}/l^m\mathbb{Z}$ modeling $i = 1$ Brauer-group local invariants when $\#S_l = 2$. -/
def brauerTwoSum (l m : ℕ) : (Fin 2 → ZMod (l ^ m)) →+ ZMod (l ^ m) where
  toFun u := u 0 + u 1
  map_zero' := add_zero 0
  map_add' u v := (add_add_add_comm (u 0) (u 1) (v 0) (v 1)).symm
/-- General $k$-place level-$m$ Hasse--Brauer invariant sum $(\mathbb{Z}/l^m\mathbb{Z})^k \to_+
\mathbb{Z}/l^m\mathbb{Z}$ for $\#S_l = k$ primes above $l$. -/
def brauerPlaceSum (l m k : ℕ) : (Fin k → ZMod (l ^ m)) →+ ZMod (l ^ m) where
  toFun u := ∑ j : Fin k, u j
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib
/-- **Sharpness obstruction (ii.a) — Twist $i = 1$ Hasse--Brauer kernel at two places**:
`brauerTwoSum l m` is surjective with kernel of unbounded order $l^m$, and for $k \ge 2$ places
`brauerPlaceSum l m k` has kernel of order $(l^m)^{k - 1}$ (positive corank $k - 1 \ge 1$). -/
theorem natCard_ker_brauerPlaceSum (l m k : ℕ) [hp : Fact l.Prime] (hk : 2 ≤ k) :
    Function.Surjective (brauerTwoSum l m) ∧
      Nat.card (brauerTwoSum l m).ker = l ^ m ∧
      Function.Surjective (brauerPlaceSum l m k) ∧
      Nat.card (brauerPlaceSum l m k).ker = (l ^ m) ^ (k - 1) := by
  classical
  have instNeZeroPow : NeZero (l ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hsurj2 : Function.Surjective (brauerTwoSum l m) := fun a ↦
    ⟨fun j ↦ if j = 0 then a else 0, by simp [brauerTwoSum]⟩
  let eqvKer2 : ZMod (l ^ m) ≃+ (brauerTwoSum l m).ker :=
    { toFun := fun a ↦ ⟨![a, -a], by simp [brauerTwoSum]⟩
      invFun := fun u ↦ u.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (funext fun j ↦ by
        fin_cases j
        · rfl
        · exact (eq_neg_of_add_eq_zero_right hu).symm)
      map_add' := fun a b ↦ Subtype.ext (funext fun j ↦ by
        fin_cases j
        · rfl
        · exact neg_add a b) }
  have hcard2 : Nat.card (brauerTwoSum l m).ker = l ^ m :=
    (Nat.card_congr eqvKer2.symm.toEquiv).trans (Nat.card_zmod (l ^ m))
  let j₀ : Fin k := ⟨0, by omega⟩
  have hsurjK : Function.Surjective (brauerPlaceSum l m k) := fun a ↦
    ⟨fun j ↦ if j = j₀ then a else 0, by simp [brauerPlaceSum]⟩
  let quotK := QuotientAddGroup.quotientKerEquivOfSurjective (brauerPlaceSum l m k) hsurjK
  have hlagK : Nat.card (brauerPlaceSum l m k).ker * (brauerPlaceSum l m k).ker.index =
      Nat.card (Fin k → ZMod (l ^ m)) :=
    AddSubgroup.card_mul_index (brauerPlaceSum l m k).ker
  have hidxK : (brauerPlaceSum l m k).ker.index = l ^ m :=
    (Nat.card_congr quotK.toEquiv).trans (Nat.card_zmod (l ^ m))
  have hdomK : Nat.card (Fin k → ZMod (l ^ m)) = (l ^ m) ^ (k - 1) * (l ^ m) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hidxK, hdomK] at hlagK
  have hcardK : Nat.card (brauerPlaceSum l m k).ker = (l ^ m) ^ (k - 1) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos m) hlagK
  exact ⟨hsurj2, hcard2, hsurjK, hcardK⟩
/-- Discrete $l$-divisible two-place Hasse--Brauer invariant sum modeling $H^2(\mathrm{Spec}\,
\mathcal{O}_F[1/l], \mathbb{Q}_l/\mathbb{Z}_l(1))$ when $\#S_l = 2$. -/
def brauerDivisibleSum (l : ℕ) :
    (Fin 2 → AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) l) →+
      AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) l where
  toFun u := u 0 + u 1
  map_zero' := add_zero 0
  map_add' u v := (add_add_add_comm (u 0) (u 1) (v 0) (v 1)).symm
/-- **Sharpness obstruction (ii.b) — Positive divisible corank at $i = 1$**: for every prime $l$,
the kernel of `brauerDivisibleSum l` is $l$-divisible (`maxDivisibleSubgroup` equals $\top$) and
violates `HasCorankZero`. -/
theorem brauerDivisibleSum_ker_not_corankZero (l : ℕ) [hp : Fact l.Prime] :
    Function.Surjective (brauerDivisibleSum l) ∧
      maxDivisibleSubgroup l (brauerDivisibleSum l).ker = ⊤ ∧
      ¬ HasCorankZero l (brauerDivisibleSum l).ker := by
  have hsurj : Function.Surjective (brauerDivisibleSum l) := fun a ↦
    ⟨fun j ↦ if j = 0 then a else 0, by simp [brauerDivisibleSum]⟩
  have hdivP : ∀ x : AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) l, ∃ y, l • y = x := by
    rintro ⟨v, hv⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hv
    have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    let y₀ : AddCircle (1 : ℚ) := ((q / (l : ℚ) : ℚ) : AddCircle (1 : ℚ))
    have hly₀ : l • y₀ = (q : AddCircle (1 : ℚ)) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ q hl_ne]
    have hy₀_mem : y₀ ∈ AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) l :=
      AddCommGroup.mem_primaryComponent.mpr ⟨k + 1, by rw [pow_succ, mul_smul, hly₀, hk]⟩
    exact ⟨⟨y₀, hy₀_mem⟩, Subtype.ext hly₀⟩
  have htop : maxDivisibleSubgroup l (brauerDivisibleSum l).ker = ⊤ := by
    rw [maxDivisibleSubgroup_eq_top_iff]
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := hdivP (u 0)
    have hu1 : u 1 = -u 0 := eq_neg_of_add_eq_zero_right hu
    refine ⟨⟨![y, -y], by simp [brauerDivisibleSum]⟩, Subtype.ext (funext fun j ↦ ?_)⟩
    fin_cases j
    · exact hy
    · change l • (-y) = u 1
      rw [smul_neg, hy, hu1]
  have hnot : ¬ HasCorankZero l (brauerDivisibleSum l).ker := by
    rw [HasCorankZero, htop]
    intro hbot
    let x₀ : AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) l :=
      ⟨((1 / (l : ℚ) : ℚ) : AddCircle (1 : ℚ)),
       AddCommGroup.mem_primaryComponent.mpr ⟨1, by
         rw [pow_one, ← AddCircle.coe_nsmul, nsmul_eq_mul,
           mul_one_div_cancel (Nat.cast_ne_zero.mpr hp.out.ne_zero), AddCircle.coe_period]⟩⟩
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hord := AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := l) hp.out.pos
      have hval : (((1 / (l : ℚ) : ℚ) : AddCircle (1 : ℚ))) = 0 := congrArg Subtype.val h0
      rw [hval, addOrderOf_zero] at hord
      exact hp.out.ne_one hord.symm
    let k₀ : (brauerDivisibleSum l).ker := ⟨![x₀, -x₀], by simp [brauerDivisibleSum]⟩
    have hk₀_top : k₀ ∈ (⊤ : AddSubgroup (brauerDivisibleSum l).ker) := AddSubgroup.mem_top k₀
    rw [hbot, AddSubgroup.mem_bot] at hk₀_top
    exact hx₀_ne (congrFun (congrArg Subtype.val hk₀_top) 0)
  exact ⟨hsurj, htop, hnot⟩
/-- Concrete $2$-adic parity reduction $\mathbb{Z}/4\mathbb{Z} \to_+ \mathbb{Z}/2\mathbb{Z}$ at
the even prime $l = 2$. -/
def twoAdicParityHom : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
/-- Surjectivity and order-$2$ kernel of `twoAdicParityHom`. -/
theorem twoAdicParityHom_surjective_and_ker :
    Function.Surjective twoAdicParityHom ∧ Nat.card twoAdicParityHom.ker = 2 := by
  have hsurj : Function.Surjective twoAdicParityHom := ZMod.castHom_surjective (by decide : 2 ∣ 4)
  let quotEqv := QuotientAddGroup.quotientKerEquivOfSurjective twoAdicParityHom hsurj
  have hlag := AddSubgroup.card_mul_index twoAdicParityHom.ker
  have hidx : twoAdicParityHom.ker.index = 2 :=
    (Nat.card_congr quotEqv.toEquiv).trans (Nat.card_zmod 2)
  rw [hidx, Nat.card_zmod 4] at hlag
  exact ⟨hsurj, by omega⟩
/-- **Sharpness obstruction (iii) — Even prime $l = 2$ ($\mathrm{cd}_2 = 3$, $H^3 \simeq
\mathbb{Z}/2\mathbb{Z} \neq 0$)**: an exact Kummer--Bockstein sequence $0 \to 0 \to
\mathbb{Z}/2\mathbb{Z} \xrightarrow{\mathrm{id}} \mathbb{Z}/2\mathbb{Z}$ with
$H^2(\mathbb{Q}_2(i)) = 0$ yet non-surjective $q_\infty$ and $|H^2(\mathbb{Q}_2/\mathbb{Z}_2(i))|
= 2$. -/
theorem even_prime_two_real_obstruction :
    ∃ (pTwo : (⊥ : Submodule (@PadicInt 2 ⟨Nat.prime_two⟩) (@PadicInt 2 ⟨Nat.prime_two⟩)) →+
        (⊥ : Submodule (@Padic 2 ⟨Nat.prime_two⟩) (@Padic 2 ⟨Nat.prime_two⟩)))
      (qTwo : (⊥ : Submodule (@Padic 2 ⟨Nat.prime_two⟩) (@Padic 2 ⟨Nat.prime_two⟩)) →+ ZMod 2)
      (betaTwo : ZMod 2 →+ ZMod 2),
      Function.Exact pTwo qTwo ∧ Function.Exact qTwo betaTwo ∧
        ¬ Function.Surjective qTwo ∧ Nat.card (ZMod 2) = 2 := by
  refine ⟨0, 0, AddMonoidHom.id (ZMod 2),
    fun y ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim 0 y⟩, fun _ ↦ rfl⟩,
    fun z ↦ ⟨fun hz ↦ ⟨0, hz.symm⟩, fun ⟨w, hw⟩ ↦ hw.symm⟩, ?_, Nat.card_zmod 2⟩
  intro hsurj
  obtain ⟨_, hw⟩ := hsurj (1 : ZMod 2)
  exact one_ne_zero hw.symm

end GroundRealizationsAndSharpness

end NumberTheory.EtaleCohomology.DivisibleCorankZero
