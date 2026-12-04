module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevichCore1
public import PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevichCore2
import Mathlib.Tactic

public section

/-!
# Graded Formal Series, Infinitesimal Braided Towers, Drinfeld Associators, and the
Combinatorial Kontsevich Integral of Framed Knotted Trivalent Graphs

Building on `KnottedTrivalentKontsevichCore1` and `KnottedTrivalentKontsevichCore2`, this module
formalizes:
1. Graded-complete formal power series `FormalSeries A`, order filtration `HasOrderGe`, and
   formal exponentials `FormalSeries.exp`.
2. Strand algebra towers `StrandTower k`, infinitesimal braided chord-diagram towers
   `InfinitesimalBraidedTower k`, and Drinfeld associators `DrinfeldAssociator` with functorial
   pushforward.
3. Strand- and edge-indexed framed knotted trivalent graph expressions `KTGExpr`, coherence and
   isotopy relations `KTGRel` (pentagon, hexagon, framing-unzip, deletion, triangle, splicing),
   and the combinatorial Kontsevich integral `kontsevichIntegral` valued in `KontsevichTarget`.
4. Universal finite-type (Vassiliev) vanishing and leading-symbol theorems via `singularize`,
   and specialization to metric Lie algebra weight systems (`LieStrandTower`, `quantumLieTarget`,
   and `quantumLieInvariant`).
-/

namespace PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich

open scoped BigOperators

/-! ## Section 1: Graded-Complete Formal Power Series -/

/-- Formal power series $\sum_{n \ge 0} a_n h^n$ with coefficients in a (possibly
noncommutative) ring $A$. -/
@[ext]
structure FormalSeries (A : Type*) where
  /-- The degree-$n$ coefficient of the formal power series. -/
  coeff : ℕ → A

namespace FormalSeries

section RingOps

variable {A : Type*} [Ring A]

instance : Zero (FormalSeries A) := ⟨⟨fun _ => 0⟩⟩
instance : One (FormalSeries A) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
instance : Add (FormalSeries A) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
instance : Neg (FormalSeries A) := ⟨fun f => ⟨fun n => - f.coeff n⟩⟩
instance : Sub (FormalSeries A) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩

/-- Cauchy product on formal series. -/
instance : Mul (FormalSeries A) :=
  ⟨fun f g => ⟨fun n => ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2⟩⟩

@[simp] lemma zero_coeff (n : ℕ) : (0 : FormalSeries A).coeff n = 0 := rfl
@[simp] lemma one_coeff (n : ℕ) : (1 : FormalSeries A).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : FormalSeries A) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] lemma neg_coeff (f : FormalSeries A) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl
@[simp] lemma sub_coeff (f g : FormalSeries A) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl
lemma mul_coeff (f g : FormalSeries A) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ Finset.antidiagonal n, f.coeff p.1 * g.coeff p.2 := rfl

lemma mul_assoc' (f g h : FormalSeries A) : f * g * h = f * (g * h) := by
  ext n; simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ (fun _ _ => mul_assoc _ _ _)
  all_goals (rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx
             simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢)
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · simp [hx.2]
  · simp [hx.2]

lemma one_mul' (f : FormalSeries A) : 1 * f = f := by
  ext n; rw [mul_coeff, Finset.sum_eq_single (0, n) (fun p hp hne => by
    rw [Finset.mem_antidiagonal] at hp
    simp [show p.1 ≠ 0 from fun h1 => hne (by ext <;> omega)]) (by simp)]; simp
lemma mul_one' (f : FormalSeries A) : f * 1 = f := by
  ext n; rw [mul_coeff, Finset.sum_eq_single (n, 0) (fun p hp hne => by
    rw [Finset.mem_antidiagonal] at hp
    simp [show p.2 ≠ 0 from fun h0 => hne (by ext <;> omega)]) (by simp)]; simp
lemma left_distrib' (f g h : FormalSeries A) : f * (g + h) = f * g + f * h := by
  ext n; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
lemma right_distrib' (f g h : FormalSeries A) : (f + g) * h = f * h + g * h := by
  ext n; simp only [add_coeff, mul_coeff, add_mul, Finset.sum_add_distrib]

instance : Ring (FormalSeries A) where
  add_assoc f g h := by ext n; exact add_assoc _ _ _
  zero_add f := by ext n; exact zero_add _
  add_zero f := by ext n; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext n; exact neg_add_cancel _
  add_comm f g := by ext n; exact add_comm _ _
  sub_eq_add_neg f g := by ext n; exact sub_eq_add_neg _ _
  mul_assoc := mul_assoc'
  zero_mul f := by ext n; simp [mul_coeff]
  mul_zero f := by ext n; simp [mul_coeff]
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'

/-- Filtration predicate: all coefficients of degree strictly less than $n$ vanish. -/
@[expose] def HasOrderGe (n : ℕ) (f : FormalSeries A) : Prop := ∀ d < n, f.coeff d = 0
lemma hasOrderGe_zero (f : FormalSeries A) : f.HasOrderGe 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)
lemma HasOrderGe.add {n : ℕ} {f g : FormalSeries A} (hf : f.HasOrderGe n) (hg : g.HasOrderGe n) :
    (f + g).HasOrderGe n := fun d hd => by simp [hf d hd, hg d hd]
lemma HasOrderGe.sub {n : ℕ} {f g : FormalSeries A} (hf : f.HasOrderGe n) (hg : g.HasOrderGe n) :
    (f - g).HasOrderGe n := fun d hd => by simp [hf d hd, hg d hd]
lemma HasOrderGe.mul {m n : ℕ} {f g : FormalSeries A}
    (hf : f.HasOrderGe m) (hg : g.HasOrderGe n) : (f * g).HasOrderGe (m + n) := by
  intro d hd; rw [mul_coeff]; refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : p.1 < m
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]
lemma HasOrderGe.mul_coeff {m n : ℕ} {f g : FormalSeries A}
    (hf : f.HasOrderGe m) (hg : g.HasOrderGe n) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [FormalSeries.mul_coeff]; refine Finset.sum_eq_single (m, n) ?_ ?_
  · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a < m
    · simp [hf a ha]
    · simp [hg b (by by_contra h; exact hne (Prod.ext (by omega) (by omega)))]
  · intro h; rw [Finset.mem_antidiagonal] at h; exact (h rfl).elim

/-- Coefficientwise application of a ring homomorphism to a formal series. -/
@[expose] def map {B : Type*} [Ring B] (φ : A →+* B) : FormalSeries A →+* FormalSeries B where
  toFun f := ⟨fun n => φ (f.coeff n)⟩
  map_one' := by ext n; by_cases h : n = 0 <;> simp [h]
  map_mul' f g := by ext n; simp [mul_coeff, map_sum, map_mul]
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp
@[simp] lemma map_coeff {B : Type*} [Ring B] (φ : A →+* B) (f : FormalSeries A) (n : ℕ) :
    (FormalSeries.map φ f).coeff n = φ (f.coeff n) := rfl
lemma map_id (f : FormalSeries A) : FormalSeries.map (RingHom.id A) f = f := by ext n; rfl
lemma map_comp {B C : Type*} [Ring B] [Ring C] (ψ : B →+* C) (φ : A →+* B) (f : FormalSeries A) :
    FormalSeries.map (ψ.comp φ) f = FormalSeries.map ψ (FormalSeries.map φ f) := by ext n; rfl
lemma map_hasOrderGe {B : Type*} [Ring B] (φ : A →+* B) {n : ℕ} {f : FormalSeries A}
    (hf : f.HasOrderGe n) : (FormalSeries.map φ f).HasOrderGe n := fun d hd => by simp [hf d hd]

/-- Bilinear tensor product lifted to formal series. -/
@[expose] def mapBilin {B C : Type*} [Ring C] (μ : A → B → C)
    (f : FormalSeries A) (g : FormalSeries B) : FormalSeries C where
  coeff n := ∑ p ∈ Finset.antidiagonal n, μ (f.coeff p.1) (g.coeff p.2)
omit [Ring A] in
@[simp] lemma mapBilin_coeff {B C : Type*} [Ring C] (μ : A → B → C)
    (f : FormalSeries A) (g : FormalSeries B) (n : ℕ) :
    (mapBilin μ f g).coeff n = ∑ p ∈ Finset.antidiagonal n, μ (f.coeff p.1) (g.coeff p.2) := rfl
lemma mapBilin_hasOrderGe {B C : Type*} [Ring B] [Ring C] (μ : A → B → C)
    (hzl : ∀ y, μ 0 y = 0) (hzr : ∀ x, μ x 0 = 0) {m n : ℕ} {f : FormalSeries A}
    {g : FormalSeries B} (hf : f.HasOrderGe m) (hg : g.HasOrderGe n) :
    (mapBilin μ f g).HasOrderGe (m + n) := by
  intro d hd; rw [mapBilin_coeff]; refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.1 m with h1 | h1
  · rw [hf p.1 h1, hzl]
  · rw [hg p.2 (by omega), hzr]
lemma mapBilin_one_left {B C : Type*} [Ring C] (μ : A → B → C)
    (hzl : ∀ y, μ 0 y = 0) (g : FormalSeries B) (n : ℕ) :
    (mapBilin μ 1 g).coeff n = μ 1 (g.coeff n) := by
  rw [mapBilin_coeff, Finset.sum_eq_single (0, n) (fun p hp hne => by
    rw [Finset.mem_antidiagonal] at hp
    simp [show p.1 ≠ 0 from fun h0 => hne (by ext <;> omega), hzl]) (by simp)]; simp
omit [Ring A] in
lemma mapBilin_one_right {B C : Type*} [Ring B] [Ring C] (μ : A → B → C)
    (hzr : ∀ x, μ x 0 = 0) (f : FormalSeries A) (n : ℕ) :
    (mapBilin μ f 1).coeff n = μ (f.coeff n) 1 := by
  rw [mapBilin_coeff, Finset.sum_eq_single (n, 0) (fun p hp hne => by
    rw [Finset.mem_antidiagonal] at hp
    simp [show p.2 ≠ 0 from fun h0 => hne (by ext <;> omega), hzr]) (by simp)]; simp
end RingOps

section ExpOps

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Formal exponential $\exp(h x) = \sum_{n \ge 0} \frac{x^n}{n!} h^n \in A[[h]]$. -/
@[expose] def exp (x : A) : FormalSeries A where
  coeff n := ((n.factorial : ℚ)⁻¹) • x ^ n

@[simp] lemma exp_coeff_zero (x : A) : (exp x).coeff 0 = 1 := by simp [exp]
@[simp] lemma exp_coeff_one (x : A) : (exp x).coeff 1 = x := by simp [exp]
lemma exp_zero : exp (0 : A) = 1 := by ext n; cases n <;> simp [exp, zero_pow]

/-- Exponential law for commuting elements: $\exp(h(x+y)) = \exp(hx)\exp(hy)$. -/
lemma exp_add_of_commute {x y : A} (hxy : Commute x y) : exp (x + y) = exp x * exp y := by
  ext n; simp only [exp, mul_coeff]
  rw [hxy.add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((i.factorial : ℚ)⁻¹) • x ^ i * ((j.factorial : ℚ)⁻¹) • y ^ j)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]; congr 1
  have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) = (n.factorial : ℚ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hnz : ∀ r : ℕ, (r.factorial : ℚ) ≠ 0 := fun r =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have := hnz m; have := hnz (n - m); have := hnz n; field_simp; rw [← hch]

lemma exp_mul_exp_neg (x : A) : exp x * exp (-x) = 1 := by
  rw [← exp_add_of_commute (Commute.neg_right (Commute.refl x)), add_neg_cancel, exp_zero]
lemma exp_neg_mul_exp (x : A) : exp (-x) * exp x = 1 := by
  rw [← exp_add_of_commute (Commute.neg_left (Commute.refl x)), neg_add_cancel, exp_zero]
lemma exp_sub_exp_neg_orderGe_one (x : A) : (exp x - exp (-x)).HasOrderGe 1 := by
  intro d hd
  obtain rfl : d = 0 := by omega
  simp [exp]
lemma exp_sub_exp_neg_coeff_one (x : A) : (exp x - exp (-x)).coeff 1 = x + x := by
  simp [exp, sub_neg_eq_add]
lemma map_exp {B : Type*} [Ring B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (x : A) :
    FormalSeries.map φ.toRingHom (exp x) = exp (φ x) := by
  ext n; simp [FormalSeries.map, exp, map_smul, map_pow]
lemma map_exp_of_qsmul {B : Type*} [Ring B] [Algebra ℚ B] (φ : A →+* B)
    (hsmul : ∀ (q : ℚ) (a : A), φ (q • a) = q • φ a) (x : A) :
    FormalSeries.map φ (exp x) = exp (φ x) := by
  ext n; simp [FormalSeries.map, exp, hsmul, map_pow]

end ExpOps

end FormalSeries

/-! ## Section 2: Strand Algebra Towers, Infinitesimal Braided Towers, and Drinfeld Associators -/

/-- A sequence of associative $k$-algebras `Alg m` indexed by strand count $m \in \mathbb{N}$,
equipped with bilinear, unital, multiplicative, associative strand tensoring, strand deletion
(counit), strand doubling (coproduct / unzip), and strand reindexing homomorphisms. -/
structure StrandTower (k : Type*) [CommRing k] [Algebra ℚ k] where
  /-- Degree-$m$ strand algebra over $k$. -/
  Alg : ℕ → Type*
  [ringInst : ∀ m, Ring (Alg m)]
  [algInst : ∀ m, Algebra k (Alg m)]
  [qAlgInst : ∀ m, Algebra ℚ (Alg m)]
  [scalarTowerInst : ∀ m, IsScalarTower ℚ k (Alg m)]
  /-- Horizontal tensor product of strand algebras. -/
  tensor : ∀ {m₁ m₂ : ℕ}, Alg m₁ → Alg m₂ → Alg (m₁ + m₂)
  tensor_one_one : ∀ {m₁ m₂ : ℕ}, tensor (1 : Alg m₁) (1 : Alg m₂) = 1
  tensor_mul : ∀ {m₁ m₂ : ℕ} (x₁ x₂ : Alg m₁) (y₁ y₂ : Alg m₂),
    tensor (x₁ * x₂) (y₁ * y₂) = tensor x₁ y₁ * tensor x₂ y₂
  tensor_add_left : ∀ {m₁ m₂ : ℕ} (x₁ x₂ : Alg m₁) (y : Alg m₂),
    tensor (x₁ + x₂) y = tensor x₁ y + tensor x₂ y
  tensor_add_right : ∀ {m₁ m₂ : ℕ} (x : Alg m₁) (y₁ y₂ : Alg m₂),
    tensor x (y₁ + y₂) = tensor x y₁ + tensor x y₂
  tensor_smul_left : ∀ {m₁ m₂ : ℕ} (c : k) (x : Alg m₁) (y : Alg m₂),
    tensor (c • x) y = c • tensor x y
  tensor_smul_right : ∀ {m₁ m₂ : ℕ} (c : k) (x : Alg m₁) (y : Alg m₂),
    tensor x (c • y) = c • tensor x y
  /-- Strand deletion (counit) ring homomorphism. -/
  delete : ∀ {m : ℕ}, Fin (m + 1) → Alg (m + 1) →+* Alg m
  delete_smul : ∀ {m : ℕ} (i : Fin (m + 1)) (c : k) (x : Alg (m + 1)),
    delete i (c • x) = c • delete i x
  /-- Strand doubling (coproduct / unzip) ring homomorphism. -/
  double : ∀ {m : ℕ}, Fin m → Alg m →+* Alg (m + 1)
  double_smul : ∀ {m : ℕ} (i : Fin m) (c : k) (x : Alg m),
    double i (c • x) = c • double i x
  /-- Strand reindexing ring homomorphism along a bijection `Fin m ≃ Fin n`. -/
  reindex : ∀ {m n : ℕ}, (Fin m ≃ Fin n) → Alg m →+* Alg n
  reindex_smul : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (c : k) (x : Alg m),
    reindex e (c • x) = c • reindex e x
  reindex_refl : ∀ {m : ℕ}, reindex (Equiv.refl (Fin m)) = RingHom.id (Alg m)
  reindex_trans : ∀ {m n p : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin p),
    reindex (e₁.trans e₂) = (reindex e₂).comp (reindex e₁)
  tensor_assoc : ∀ {m₁ m₂ m₃ : ℕ} (x : Alg m₁) (y : Alg m₂) (z : Alg m₃),
    reindex (Fin.castOrderIso (Nat.add_assoc m₁ m₂ m₃)).toEquiv (tensor (tensor x y) z) =
      tensor x (tensor y z)
  tensor_one_left : ∀ {m : ℕ} (x : Alg m),
    reindex (Fin.castOrderIso (Nat.zero_add m)).toEquiv (tensor (1 : Alg 0) x) = x
  tensor_one_right : ∀ {m : ℕ} (x : Alg m), tensor x (1 : Alg 0) = x

attribute [instance] StrandTower.ringInst StrandTower.algInst StrandTower.qAlgInst
  StrandTower.scalarTowerInst

namespace StrandTower

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- Strand permutation $\sigma_* : \mathrm{Alg}(m) \to \mathrm{Alg}(m)$ induced by `reindex`. -/
@[expose] def perm (T : StrandTower k) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    T.Alg m →+* T.Alg m := T.reindex σ
@[simp] lemma perm_one (T : StrandTower k) {m : ℕ} :
    T.perm (1 : Equiv.Perm (Fin m)) = RingHom.id (T.Alg m) := T.reindex_refl
lemma perm_mul (T : StrandTower k) {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    T.perm (σ * τ) = (T.perm σ).comp (T.perm τ) := T.reindex_trans τ σ

lemma tensor_zero_left (T : StrandTower k) {m₁ m₂ : ℕ} (y : T.Alg m₂) :
    T.tensor (0 : T.Alg m₁) y = 0 :=
  add_left_cancel (a := T.tensor (0 : T.Alg m₁) y) (by rw [← T.tensor_add_left, add_zero, add_zero])
lemma tensor_zero_right (T : StrandTower k) {m₁ m₂ : ℕ} (x : T.Alg m₁) :
    T.tensor x (0 : T.Alg m₂) = 0 :=
  add_left_cancel (a := T.tensor x (0 : T.Alg m₂))
    (by rw [← T.tensor_add_right, add_zero, add_zero])
lemma tensor_sum_left (T : StrandTower k) {m₁ m₂ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → T.Alg m₁) (y : T.Alg m₂) :
    T.tensor (∑ i ∈ s, f i) y = ∑ i ∈ s, T.tensor (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.tensor_zero_left]
  | @insert a t ha ih => rw [Finset.sum_insert ha, T.tensor_add_left, Finset.sum_insert ha, ih]
lemma tensor_sum_right (T : StrandTower k) {m₁ m₂ : ℕ} {ι : Type*} (x : T.Alg m₁)
    (s : Finset ι) (g : ι → T.Alg m₂) :
    T.tensor x (∑ i ∈ s, g i) = ∑ i ∈ s, T.tensor x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T.tensor_zero_right]
  | @insert a t ha ih => rw [Finset.sum_insert ha, T.tensor_add_right, Finset.sum_insert ha, ih]
lemma tensor_qsmul_left (T : StrandTower k) {m₁ m₂ : ℕ} (q : ℚ) (x : T.Alg m₁) (y : T.Alg m₂) :
    T.tensor (q • x) y = q • T.tensor x y := by
  rw [← smul_one_smul k q x, T.tensor_smul_left, smul_one_smul]
lemma tensor_qsmul_right (T : StrandTower k) {m₁ m₂ : ℕ} (q : ℚ) (x : T.Alg m₁) (y : T.Alg m₂) :
    T.tensor x (q • y) = q • T.tensor x y := by
  rw [← smul_one_smul k q y, T.tensor_smul_right, smul_one_smul]
lemma delete_qsmul (T : StrandTower k) {m : ℕ} (i : Fin (m + 1)) (q : ℚ) (x : T.Alg (m + 1)) :
    T.delete i (q • x) = q • T.delete i x := by
  rw [← smul_one_smul k q x, T.delete_smul, smul_one_smul]
lemma double_qsmul (T : StrandTower k) {m : ℕ} (i : Fin m) (q : ℚ) (x : T.Alg m) :
    T.double i (q • x) = q • T.double i x := by
  rw [← smul_one_smul k q x, T.double_smul, smul_one_smul]
lemma reindex_qsmul (T : StrandTower k) {m n : ℕ} (e : Fin m ≃ Fin n) (q : ℚ) (x : T.Alg m) :
    T.reindex e (q • x) = q • T.reindex e x := by
  rw [← smul_one_smul k q x, T.reindex_smul, smul_one_smul]
lemma perm_qsmul (T : StrandTower k) {m : ℕ} (σ : Equiv.Perm (Fin m)) (q : ℚ) (x : T.Alg m) :
    T.perm σ (q • x) = q • T.perm σ x := T.reindex_qsmul σ q x

/-- Lift of `T.tensor` to formal series. -/
@[expose] def tensorSeries (T : StrandTower k) {m₁ m₂ : ℕ}
    (f : FormalSeries (T.Alg m₁)) (g : FormalSeries (T.Alg m₂)) :
    FormalSeries (T.Alg (m₁ + m₂)) := FormalSeries.mapBilin T.tensor f g

lemma tensorSeries_one_one (T : StrandTower k) {m₁ m₂ : ℕ} :
    T.tensorSeries (1 : FormalSeries (T.Alg m₁)) (1 : FormalSeries (T.Alg m₂)) = 1 := by
  ext n; rw [tensorSeries, FormalSeries.mapBilin_one_left _ T.tensor_zero_left]
  cases n <;> simp [T.tensor_one_one, T.tensor_zero_right]

lemma tensorSeries_mul (T : StrandTower k) {m₁ m₂ : ℕ}
    (f₁ f₂ : FormalSeries (T.Alg m₁)) (g₁ g₂ : FormalSeries (T.Alg m₂)) :
    T.tensorSeries (f₁ * f₂) (g₁ * g₂) = T.tensorSeries f₁ g₁ * T.tensorSeries f₂ g₂ := by
  ext n; simp only [tensorSeries, FormalSeries.mapBilin_coeff, FormalSeries.mul_coeff,
    T.tensor_sum_left, T.tensor_sum_right, T.tensor_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']; simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.1.2.1 + x.2.1, x.1.2.2 + x.2.2), (x.1.2.2, x.2.2), (x.1.2.1, x.2.1)⟩)
    (fun y => ⟨⟨(y.2.2.1 + y.2.1.1, y.2.2.2 + y.2.1.2), (y.2.2.1, y.2.1.1)⟩, (y.2.2.2, y.2.1.2)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at h ⊢
    exact ⟨by omega, trivial, trivial⟩
  · rintro ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at h ⊢
    exact ⟨⟨by omega, trivial⟩, trivial⟩
  · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h; rcases h with ⟨⟨_, rfl⟩, rfl⟩; rfl
  · rintro ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal] at h
    rcases h with ⟨_, rfl, rfl⟩; rfl
lemma tensorSeries_assoc (T : StrandTower k) {m₁ m₂ m₃ : ℕ}
    (f : FormalSeries (T.Alg m₁)) (g : FormalSeries (T.Alg m₂)) (h : FormalSeries (T.Alg m₃)) :
    FormalSeries.map (T.reindex (Fin.castOrderIso (Nat.add_assoc m₁ m₂ m₃)).toEquiv)
        (T.tensorSeries (T.tensorSeries f g) h) = T.tensorSeries f (T.tensorSeries g h) := by
  ext n; simp only [FormalSeries.map_coeff, tensorSeries, FormalSeries.mapBilin_coeff,
    T.tensor_sum_left, T.tensor_sum_right, map_sum, T.tensor_assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals (rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx
             simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢)
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · simp [hx.2]
  · simp [hx.2]
lemma tensorSeries_one_left (T : StrandTower k) {m : ℕ} (f : FormalSeries (T.Alg m)) :
    FormalSeries.map (T.reindex (Fin.castOrderIso (Nat.zero_add m)).toEquiv)
        (T.tensorSeries (1 : FormalSeries (T.Alg 0)) f) = f := by
  ext n
  rw [FormalSeries.map_coeff, tensorSeries, FormalSeries.mapBilin_one_left _ T.tensor_zero_left,
    T.tensor_one_left]
lemma tensorSeries_one_right (T : StrandTower k) {m : ℕ} (f : FormalSeries (T.Alg m)) :
    T.tensorSeries f (1 : FormalSeries (T.Alg 0)) = f := by
  ext n
  rw [tensorSeries, FormalSeries.mapBilin_one_right _ T.tensor_zero_right, T.tensor_one_right]
lemma tensor_pow_one (T : StrandTower k) {m₁ m₂ : ℕ} (x : T.Alg m₁) (n : ℕ) :
    T.tensor (x ^ n) (1 : T.Alg m₂) = (T.tensor x (1 : T.Alg m₂)) ^ n := by
  induction n with
  | zero => simp [T.tensor_one_one]
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; simpa using T.tensor_mul (x ^ n) x (1 : T.Alg m₂) 1
lemma one_tensor_pow (T : StrandTower k) {m₁ m₂ : ℕ} (y : T.Alg m₂) (n : ℕ) :
    T.tensor (1 : T.Alg m₁) (y ^ n) = (T.tensor (1 : T.Alg m₁) y) ^ n := by
  induction n with
  | zero => simp [T.tensor_one_one]
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; simpa using T.tensor_mul (1 : T.Alg m₁) 1 (y ^ n) y
lemma tensorSeries_exp_one (T : StrandTower k) {m₁ m₂ : ℕ} (x : T.Alg m₁) :
    T.tensorSeries (FormalSeries.exp x) (1 : FormalSeries (T.Alg m₂)) =
      FormalSeries.exp (T.tensor x (1 : T.Alg m₂)) := by
  ext n; rw [tensorSeries, FormalSeries.mapBilin_one_right _ T.tensor_zero_right]
  simp [FormalSeries.exp, T.tensor_qsmul_left, T.tensor_pow_one]
lemma one_tensorSeries_exp (T : StrandTower k) {m₁ m₂ : ℕ} (y : T.Alg m₂) :
    T.tensorSeries (1 : FormalSeries (T.Alg m₁)) (FormalSeries.exp y) =
      FormalSeries.exp (T.tensor (1 : T.Alg m₁) y) := by
  ext n; rw [tensorSeries, FormalSeries.mapBilin_one_left _ T.tensor_zero_left]
  simp [FormalSeries.exp, T.tensor_qsmul_right, T.one_tensor_pow]
/-- Canonical ring homomorphism tensoring on the right by $1 \in \mathrm{Alg}(3)[[h]]$. -/
@[expose] def tensorRight3Hom (T : StrandTower k) (m : ℕ) :
    FormalSeries (T.Alg m) →+* FormalSeries (T.Alg (m + 3)) where
  toFun f := T.tensorSeries f (1 : FormalSeries (T.Alg 3))
  map_one' := T.tensorSeries_one_one
  map_mul' f g := by rw [← T.tensorSeries_mul f g 1 1, one_mul]
  map_zero' := by
    ext n; change (T.tensorSeries 0 1).coeff n = 0
    rw [tensorSeries, FormalSeries.mapBilin_one_right _ T.tensor_zero_right]
    simp [T.tensor_zero_left]
  map_add' f g := by
    ext n
    change (T.tensorSeries (f + g) 1).coeff n =
      (T.tensorSeries f 1).coeff n + (T.tensorSeries g 1).coeff n
    simp_rw [tensorSeries, FormalSeries.mapBilin_one_right _ T.tensor_zero_right]
    simp [T.tensor_add_left]
lemma tensorRight3Hom_orderGe (T : StrandTower k) (m n : ℕ) {f : FormalSeries (T.Alg m)}
    (hf : f.HasOrderGe n) : (T.tensorRight3Hom m f).HasOrderGe n := by
  simpa [tensorRight3Hom, tensorSeries, Nat.add_zero] using FormalSeries.mapBilin_hasOrderGe
    T.tensor T.tensor_zero_left T.tensor_zero_right hf
    (FormalSeries.hasOrderGe_zero (1 : FormalSeries (T.Alg 3)))

end StrandTower

/-- An infinitesimal braided (chord-diagram) tower over a $\mathbb{Q}$-algebra $k$: a
`StrandTower k` (modeling $\mathcal{A}(\uparrow_m)$ or quantum Lie representation targets
$\mathrm{End}(V^{\otimes m})$) equipped with symmetric chord generators satisfying the 4T and
self-chord centrality relations, compatible with `tensor`, `delete`, `double`, and `reindex`. -/
structure InfinitesimalBraidedTower (k : Type*) [CommRing k] [Algebra ℚ k]
    extends StrandTower k where
  /-- Symmetric chord generator $t_{ij} \in \mathrm{Alg}(m)$ joining strands $i$ and $j$. -/
  chord : ∀ {m : ℕ}, Fin m → Fin m → Alg m
  chord_symm : ∀ {m : ℕ} (i j : Fin m), chord i j = chord j i
  chord_comm_disjoint : ∀ {m : ℕ} (i j a b : Fin m),
    i ≠ j → a ≠ b → i ≠ a → i ≠ b → j ≠ a → j ≠ b → Commute (chord i j) (chord a b)
  chord_fourT : ∀ {m : ℕ} (i j l : Fin m),
    i ≠ j → i ≠ l → j ≠ l → Commute (chord i j) (chord i l + chord j l)
  chord_self_comm : ∀ {m : ℕ} (i a b : Fin m), Commute (chord i i) (chord a b)
  tensor_chord_left : ∀ {m₁ m₂ : ℕ} (i j : Fin m₁),
    tensor (chord i j) (1 : Alg m₂) = chord (Fin.castAdd m₂ i) (Fin.castAdd m₂ j)
  tensor_chord_right : ∀ {m₁ m₂ : ℕ} (i j : Fin m₂),
    tensor (1 : Alg m₁) (chord i j) = chord (Fin.natAdd m₁ i) (Fin.natAdd m₁ j)
  delete_chord_self : ∀ {m : ℕ} (i j : Fin (m + 1)), delete i (chord i j) = 0
  delete_chord_succAbove : ∀ {m : ℕ} (i : Fin (m + 1)) (a b : Fin m),
    delete i (chord (i.succAbove a) (i.succAbove b)) = chord a b
  double_chord_ne : ∀ {m : ℕ} (i a b : Fin m), a ≠ i → b ≠ i →
    double i (chord a b) = chord (i.castSucc.succAbove a) (i.castSucc.succAbove b)
  double_chord_left : ∀ {m : ℕ} (i b : Fin m), b ≠ i →
    double i (chord i b) =
      chord i.castSucc (i.castSucc.succAbove b) + chord i.succ (i.castSucc.succAbove b)
  double_chord_self : ∀ {m : ℕ} (i : Fin m),
    double i (chord i i) =
      chord i.castSucc i.castSucc + chord i.castSucc i.succ +
        chord i.succ i.castSucc + chord i.succ i.succ
  reindex_chord : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (i j : Fin m),
    reindex e (chord i j) = chord (e i) (e j)

namespace InfinitesimalBraidedTower
variable {k : Type*} [CommRing k] [Algebra ℚ k]
@[simp] lemma perm_chord (T : InfinitesimalBraidedTower k) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    T.perm σ (T.chord i j) = T.chord (σ i) (σ j) := T.reindex_chord σ i j
lemma delete_chord_self_right (T : InfinitesimalBraidedTower k) {m : ℕ} (i j : Fin (m + 1)) :
    T.delete i (T.chord j i) = 0 := by rw [T.chord_symm, T.delete_chord_self]
/-- The formal $R$-matrix $R = \exp(\frac{h}{2} t_{01})$ in `FormalSeries (T.Alg 2)`. -/
@[expose] def RMatrix (T : InfinitesimalBraidedTower k) : FormalSeries (T.Alg 2) :=
  FormalSeries.exp ((1 / 2 : ℚ) • T.chord 0 1)
/-- The inverse formal $R$-matrix $R^{-1} = \exp(-\frac{h}{2} t_{01})$. -/
@[expose] def RMatrixInv (T : InfinitesimalBraidedTower k) : FormalSeries (T.Alg 2) :=
  FormalSeries.exp (-(1 / 2 : ℚ) • T.chord 0 1)
lemma RMatrix_mul_inv (T : InfinitesimalBraidedTower k) : T.RMatrix * T.RMatrixInv = 1 := by
  simpa [RMatrix, RMatrixInv, neg_smul] using
    FormalSeries.exp_mul_exp_neg ((1 / 2 : ℚ) • T.chord 0 1)
lemma RMatrixInv_mul (T : InfinitesimalBraidedTower k) : T.RMatrixInv * T.RMatrix = 1 := by
  simpa [RMatrix, RMatrixInv, neg_smul] using
    FormalSeries.exp_neg_mul_exp ((1 / 2 : ℚ) • T.chord 0 1)
lemma double_zero_RMatrix (T : InfinitesimalBraidedTower k) :
    FormalSeries.map (T.double 0) T.RMatrix =
      FormalSeries.exp ((1 / 2 : ℚ) • (T.chord 0 2 + T.chord 1 2)) := by
  rw [RMatrix, FormalSeries.map_exp_of_qsmul (T.double 0) (T.double_qsmul 0),
    T.double_qsmul 0, T.double_chord_left 0 1 (by decide)]; rfl
lemma double_zero_RMatrixInv (T : InfinitesimalBraidedTower k) :
    FormalSeries.map (T.double 0) T.RMatrixInv =
      FormalSeries.exp (-(1 / 2 : ℚ) • (T.chord 0 2 + T.chord 1 2)) := by
  rw [RMatrixInv, FormalSeries.map_exp_of_qsmul (T.double 0) (T.double_qsmul 0),
    neg_smul, map_neg, T.double_qsmul 0, T.double_chord_left 0 1 (by decide), ← neg_smul]; rfl
/-- The 3-strand reversal permutation $(0, 1, 2) \mapsto (2, 1, 0)$. -/
@[expose] def rev3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
/-- The cyclic permutation $(0, 1, 2) \mapsto (2, 0, 1)$ used in the hexagon equation. -/
@[expose] def cyc312 : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 2)
/-- The transposition swapping strands $1$ and $2$ in $\mathrm{Fin}\ 3$. -/
@[expose] def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
/-- A morphism of infinitesimal braided towers (for example, a Lie algebra weight system). -/
structure Hom (T₁ T₂ : InfinitesimalBraidedTower k) where
  /-- Degree-$m$ $\mathbb{Q}$-algebra homomorphism between strand algebras. -/
  mapAlg : ∀ m : ℕ, T₁.Alg m →ₐ[ℚ] T₂.Alg m
  map_chord : ∀ {m : ℕ} (i j : Fin m), mapAlg m (T₁.chord i j) = T₂.chord i j
  map_tensor : ∀ {m₁ m₂ : ℕ} (x : T₁.Alg m₁) (y : T₁.Alg m₂),
    mapAlg (m₁ + m₂) (T₁.tensor x y) = T₂.tensor (mapAlg m₁ x) (mapAlg m₂ y)
  map_delete : ∀ {m : ℕ} (i : Fin (m + 1)) (x : T₁.Alg (m + 1)),
    mapAlg m (T₁.delete i x) = T₂.delete i (mapAlg (m + 1) x)
  map_double : ∀ {m : ℕ} (i : Fin m) (x : T₁.Alg m),
    mapAlg (m + 1) (T₁.double i x) = T₂.double i (mapAlg m x)
  map_reindex : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (x : T₁.Alg m),
    mapAlg n (T₁.reindex e x) = T₂.reindex e (mapAlg m x)
lemma Hom.map_perm {T₁ T₂ : InfinitesimalBraidedTower k} (F : Hom T₁ T₂)
    {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : T₁.Alg m) :
    F.mapAlg m (T₁.perm σ x) = T₂.perm σ (F.mapAlg m x) := F.map_reindex σ x
end InfinitesimalBraidedTower

/-- A Drinfeld associator $\Phi \in \mathrm{Alg}(3)[[h]]$ in an infinitesimal braided tower $T$. -/
structure DrinfeldAssociator {k : Type*} [CommRing k] [Algebra ℚ k]
    (T : InfinitesimalBraidedTower k) where
  /-- The 3-strand associator formal series $\Phi \in \mathrm{Alg}(3)[[h]]$. -/
  phi : FormalSeries (T.Alg 3)
  /-- Two-sided inverse associator series $\Phi^{-1} \in \mathrm{Alg}(3)[[h]]$. -/
  phiInv : FormalSeries (T.Alg 3)
  mul_inv : phi * phiInv = 1
  inv_mul : phiInv * phi = 1
  coeff_zero : phi.coeff 0 = 1
  coeff_one : phi.coeff 1 = 0
  pentagon :
    (T.tensorSeries (m₁ := 1) (m₂ := 3) 1 phi) * (FormalSeries.map (T.double 1) phi) *
      (T.tensorSeries (m₁ := 3) (m₂ := 1) phi 1) =
    (FormalSeries.map (T.double 2) phi) * (FormalSeries.map (T.double 0) phi)
  hexagon_pos :
    FormalSeries.map (T.double 0) T.RMatrix =
      (FormalSeries.map (T.perm InfinitesimalBraidedTower.cyc312) phi) *
      (FormalSeries.map (T.perm InfinitesimalBraidedTower.swap12)
        (T.tensorSeries (m₁ := 2) (m₂ := 1) T.RMatrix 1)) *
      (FormalSeries.map (T.perm InfinitesimalBraidedTower.swap12) phiInv) *
      (T.tensorSeries (m₁ := 1) (m₂ := 2) 1 T.RMatrix) * phi
  hexagon_neg :
    FormalSeries.map (T.double 0) T.RMatrixInv =
      (FormalSeries.map (T.perm InfinitesimalBraidedTower.cyc312) phi) *
      (FormalSeries.map (T.perm InfinitesimalBraidedTower.swap12)
        (T.tensorSeries (m₁ := 2) (m₂ := 1) T.RMatrixInv 1)) *
      (FormalSeries.map (T.perm InfinitesimalBraidedTower.swap12) phiInv) *
      (T.tensorSeries (m₁ := 1) (m₂ := 2) 1 T.RMatrixInv) * phi
  duality : FormalSeries.map (T.perm InfinitesimalBraidedTower.rev3) phi = phiInv
  counit : ∀ i : Fin 3, FormalSeries.map (T.delete i) phi = 1

namespace DrinfeldAssociator

variable {k : Type*} [CommRing k] [Algebra ℚ k] {T₁ T₂ : InfinitesimalBraidedTower k}

private lemma map_tensorSeries (F : InfinitesimalBraidedTower.Hom T₁ T₂) {m₁ m₂ : ℕ}
    (f : FormalSeries (T₁.Alg m₁)) (g : FormalSeries (T₁.Alg m₂)) :
    FormalSeries.map (F.mapAlg (m₁ + m₂)).toRingHom (T₁.tensorSeries f g) =
      T₂.tensorSeries (FormalSeries.map (F.mapAlg m₁).toRingHom f)
        (FormalSeries.map (F.mapAlg m₂).toRingHom g) := by
  ext n; simp [StrandTower.tensorSeries, FormalSeries.map, FormalSeries.mapBilin, map_sum,
    F.map_tensor]
private lemma map_double_series (F : InfinitesimalBraidedTower.Hom T₁ T₂) {m : ℕ}
    (i : Fin m) (f : FormalSeries (T₁.Alg m)) :
    FormalSeries.map (F.mapAlg (m + 1)).toRingHom (FormalSeries.map (T₁.double i) f) =
      FormalSeries.map (T₂.double i) (FormalSeries.map (F.mapAlg m).toRingHom f) := by
  ext n; simp [FormalSeries.map, F.map_double]
private lemma map_perm_series (F : InfinitesimalBraidedTower.Hom T₁ T₂) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (f : FormalSeries (T₁.Alg m)) :
    FormalSeries.map (F.mapAlg m).toRingHom (FormalSeries.map (T₁.perm σ) f) =
      FormalSeries.map (T₂.perm σ) (FormalSeries.map (F.mapAlg m).toRingHom f) := by
  ext n; simp [FormalSeries.map, F.map_perm]
private lemma map_RMatrix (F : InfinitesimalBraidedTower.Hom T₁ T₂) :
    FormalSeries.map (F.mapAlg 2).toRingHom T₁.RMatrix = T₂.RMatrix := by
  simpa [InfinitesimalBraidedTower.RMatrix, map_smul, F.map_chord] using
    FormalSeries.map_exp (F.mapAlg 2) ((1 / 2 : ℚ) • T₁.chord 0 1)
private lemma map_RMatrixInv (F : InfinitesimalBraidedTower.Hom T₁ T₂) :
    FormalSeries.map (F.mapAlg 2).toRingHom T₁.RMatrixInv = T₂.RMatrixInv := by
  simpa [InfinitesimalBraidedTower.RMatrixInv, map_smul, F.map_chord] using
    FormalSeries.map_exp (F.mapAlg 2) (-(1 / 2 : ℚ) • T₁.chord 0 1)

/-- A morphism of infinitesimal braided towers preserves the pentagon equation. -/
theorem map_pentagon (F : InfinitesimalBraidedTower.Hom T₁ T₂) (Φ : DrinfeldAssociator T₁) :
    (T₂.tensorSeries (m₁ := 1) (m₂ := 3) 1 (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi)) *
      (FormalSeries.map (T₂.double 1) (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi)) *
      (T₂.tensorSeries (m₁ := 3) (m₂ := 1) (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi) 1) =
    (FormalSeries.map (T₂.double 2) (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi)) *
      (FormalSeries.map (T₂.double 0) (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi)) := by
  have h := congrArg (FormalSeries.map (F.mapAlg 4).toRingHom) Φ.pentagon; simp only [map_mul] at h
  rw [map_tensorSeries F (m₁ := 1) (m₂ := 3), map_tensorSeries F (m₁ := 3) (m₂ := 1),
    map_double_series, map_double_series, map_double_series, map_one] at h; exact h

lemma map_hexagon_pos (F : InfinitesimalBraidedTower.Hom T₁ T₂) (Φ : DrinfeldAssociator T₁) :
    FormalSeries.map (T₂.double 0) T₂.RMatrix =
      (FormalSeries.map (T₂.perm InfinitesimalBraidedTower.cyc312)
        (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi)) *
      (FormalSeries.map (T₂.perm InfinitesimalBraidedTower.swap12)
        (T₂.tensorSeries (m₁ := 2) (m₂ := 1) T₂.RMatrix 1)) *
      (FormalSeries.map (T₂.perm InfinitesimalBraidedTower.swap12)
        (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phiInv)) *
      (T₂.tensorSeries (m₁ := 1) (m₂ := 2) 1 T₂.RMatrix) *
      (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi) := by
  have h := congrArg (FormalSeries.map (F.mapAlg 3).toRingHom) Φ.hexagon_pos
  simp only [map_mul, map_double_series, map_perm_series] at h
  rw [map_tensorSeries F (m₁ := 2) (m₂ := 1), map_tensorSeries F (m₁ := 1) (m₂ := 2),
    map_RMatrix, map_one] at h; exact h

lemma map_hexagon_neg (F : InfinitesimalBraidedTower.Hom T₁ T₂) (Φ : DrinfeldAssociator T₁) :
    FormalSeries.map (T₂.double 0) T₂.RMatrixInv =
      (FormalSeries.map (T₂.perm InfinitesimalBraidedTower.cyc312)
        (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi)) *
      (FormalSeries.map (T₂.perm InfinitesimalBraidedTower.swap12)
        (T₂.tensorSeries (m₁ := 2) (m₂ := 1) T₂.RMatrixInv 1)) *
      (FormalSeries.map (T₂.perm InfinitesimalBraidedTower.swap12)
        (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phiInv)) *
      (T₂.tensorSeries (m₁ := 1) (m₂ := 2) 1 T₂.RMatrixInv) *
      (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi) := by
  have h := congrArg (FormalSeries.map (F.mapAlg 3).toRingHom) Φ.hexagon_neg
  simp only [map_mul, map_double_series, map_perm_series] at h
  rw [map_tensorSeries F (m₁ := 2) (m₂ := 1), map_tensorSeries F (m₁ := 1) (m₂ := 2),
    map_RMatrixInv, map_one] at h; exact h

lemma map_duality (F : InfinitesimalBraidedTower.Hom T₁ T₂) (Φ : DrinfeldAssociator T₁) :
    FormalSeries.map (T₂.perm InfinitesimalBraidedTower.rev3)
      (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi) =
      FormalSeries.map (F.mapAlg 3).toRingHom Φ.phiInv := by
  simpa only [map_perm_series] using congrArg (FormalSeries.map (F.mapAlg 3).toRingHom) Φ.duality

lemma map_counit (F : InfinitesimalBraidedTower.Hom T₁ T₂) (Φ : DrinfeldAssociator T₁)
    (i : Fin 3) :
    FormalSeries.map (T₂.delete i) (FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi) = 1 := by
  have h := congrArg (FormalSeries.map (F.mapAlg 2).toRingHom) (Φ.counit i)
  rw [map_one] at h; rw [← h]; ext n
  simpa [FormalSeries.map] using (F.map_delete i (Φ.phi.coeff n)).symm

/-- Functorial pushforward of a Drinfeld associator along a tower morphism. -/
@[expose] def map (F : InfinitesimalBraidedTower.Hom T₁ T₂) (Φ : DrinfeldAssociator T₁) :
    DrinfeldAssociator T₂ where
  phi := FormalSeries.map (F.mapAlg 3).toRingHom Φ.phi
  phiInv := FormalSeries.map (F.mapAlg 3).toRingHom Φ.phiInv
  mul_inv := by rw [← map_mul, Φ.mul_inv, map_one]
  inv_mul := by rw [← map_mul, Φ.inv_mul, map_one]
  coeff_zero := by change (F.mapAlg 3) (Φ.phi.coeff 0) = 1; rw [Φ.coeff_zero, map_one]
  coeff_one := by change (F.mapAlg 3) (Φ.phi.coeff 1) = 0; rw [Φ.coeff_one, map_zero]
  pentagon := map_pentagon F Φ
  hexagon_pos := map_hexagon_pos F Φ
  hexagon_neg := map_hexagon_neg F Φ
  duality := map_duality F Φ
  counit := map_counit F Φ

end DrinfeldAssociator

/-! ## Section 3: Framed Knotted Trivalent Graphs (`KTG`) and the
Combinatorial Kontsevich Integral -/

/-- Placement of an associator ($I$-$H$) move on an $m$-strand object. -/
inductive AssocSite : ℕ → Type
  | slice {m : ℕ} (k : ℕ) (hk : k + 3 ≤ m) (σ : Equiv.Perm (Fin 3)) : AssocSite m
  | double (d : Fin 3) : AssocSite 4

/-- Inductive syntax of strand- and edge-indexed framed knotted trivalent graph (KTG)
expressions. -/
inductive KTGExpr : ℕ → Type
  | unknot (f : ℤ) : KTGExpr 1
  | theta (f₀ f₁ f₂ : ℤ) : KTGExpr 3
  | tetrahedron : KTGExpr 6
  | relabel {m n : ℕ} (e : Fin m ≃ Fin n) (G : KTGExpr m) : KTGExpr n
  | twist {m : ℕ} (e : Fin m) (k : ℤ) (G : KTGExpr m) : KTGExpr m
  | disjointUnion {m₁ m₂ : ℕ} (G₁ : KTGExpr m₁) (G₂ : KTGExpr m₂) : KTGExpr (m₁ + m₂)
  | connectedSum {m₁ m₂ : ℕ} (e₁ : Fin (m₁ + 1)) (e₂ : Fin (m₂ + 1))
      (G₁ : KTGExpr (m₁ + 1)) (G₂ : KTGExpr (m₂ + 1)) : KTGExpr (m₁ + m₂ + 1)
  | edgeDelete {m : ℕ} (e : Fin (m + 1)) (G : KTGExpr (m + 1)) : KTGExpr m
  | edgeUnzip {m : ℕ} (e : Fin m) (G : KTGExpr m) : KTGExpr (m + 1)
  | triangle {m : ℕ} (v : ℕ) (G : KTGExpr m) : KTGExpr (m + 3)
  | assocMove {m : ℕ} (pos : Bool) (site : AssocSite m) (G : KTGExpr m) : KTGExpr m
  | braidMove {m : ℕ} (pos : Bool) (i j : Fin m) (G : KTGExpr m) : KTGExpr m

/-- Associativity reindexing equivalence for disjoint-union strand counts. -/
@[expose] def finAddAssocEquiv (m₁ m₂ m₃ : ℕ) : Fin ((m₁ + m₂) + m₃) ≃ Fin (m₁ + (m₂ + m₃)) :=
  (Fin.castOrderIso (Nat.add_assoc m₁ m₂ m₃)).toEquiv
/-- Left-unit reindexing equivalence for connected-sum strand counts. -/
@[expose] def finZeroAddSuccEquiv (m : ℕ) : Fin (0 + m + 1) ≃ Fin (m + 1) :=
  (Fin.castOrderIso (by omega)).toEquiv
/-- Associativity reindexing equivalence for connected-sum strand counts. -/
@[expose] def finConnSumAssocEquiv (m₁ m₂ m₃ : ℕ) :
    Fin ((m₁ + m₂) + m₃ + 1) ≃ Fin (m₁ + (m₂ + m₃) + 1) := (Fin.castOrderIso (by omega)).toEquiv

/-- Isotopy and KTG coherence equivalence relation on indexed `KTGExpr` expressions. -/
inductive KTGRel : ∀ {m : ℕ}, KTGExpr m → KTGExpr m → Prop
  | refl {m : ℕ} (G : KTGExpr m) : KTGRel G G
  | symm {m : ℕ} {G₁ G₂ : KTGExpr m} : KTGRel G₁ G₂ → KTGRel G₂ G₁
  | trans {m : ℕ} {G₁ G₂ G₃ : KTGExpr m} : KTGRel G₁ G₂ → KTGRel G₂ G₃ → KTGRel G₁ G₃
  | relabel_congr {m n : ℕ} (e : Fin m ≃ Fin n) {G₁ G₂ : KTGExpr m} :
      KTGRel G₁ G₂ → KTGRel (.relabel e G₁) (.relabel e G₂)
  | twist_congr {m : ℕ} (e : Fin m) (k : ℤ) {G₁ G₂ : KTGExpr m} :
      KTGRel G₁ G₂ → KTGRel (.twist e k G₁) (.twist e k G₂)
  | disjointUnion_congr {m₁ m₂ : ℕ} {G₁ G₁' : KTGExpr m₁} {G₂ G₂' : KTGExpr m₂} :
      KTGRel G₁ G₁' → KTGRel G₂ G₂' → KTGRel (.disjointUnion G₁ G₂) (.disjointUnion G₁' G₂')
  | connectedSum_congr {m₁ m₂ : ℕ} (e₁ : Fin (m₁ + 1)) (e₂ : Fin (m₂ + 1))
      {G₁ G₁' : KTGExpr (m₁ + 1)} {G₂ G₂' : KTGExpr (m₂ + 1)} :
      KTGRel G₁ G₁' → KTGRel G₂ G₂' →
        KTGRel (.connectedSum e₁ e₂ G₁ G₂) (.connectedSum e₁ e₂ G₁' G₂')
  | edgeDelete_congr {m : ℕ} (e : Fin (m + 1)) {G₁ G₂ : KTGExpr (m + 1)} :
      KTGRel G₁ G₂ → KTGRel (.edgeDelete e G₁) (.edgeDelete e G₂)
  | edgeUnzip_congr {m : ℕ} (e : Fin m) {G₁ G₂ : KTGExpr m} :
      KTGRel G₁ G₂ → KTGRel (.edgeUnzip e G₁) (.edgeUnzip e G₂)
  | triangle_congr {m : ℕ} (v : ℕ) {G₁ G₂ : KTGExpr m} :
      KTGRel G₁ G₂ → KTGRel (.triangle v G₁) (.triangle v G₂)
  | assocMove_congr {m : ℕ} (pos : Bool) (site : AssocSite m) {G₁ G₂ : KTGExpr m} :
      KTGRel G₁ G₂ → KTGRel (.assocMove pos site G₁) (.assocMove pos site G₂)
  | braidMove_congr {m : ℕ} (pos : Bool) (i j : Fin m) {G₁ G₂ : KTGExpr m} :
      KTGRel G₁ G₂ → KTGRel (.braidMove pos i j G₁) (.braidMove pos i j G₂)
  | relabel_refl {m : ℕ} (G : KTGExpr m) : KTGRel (.relabel (Equiv.refl (Fin m)) G) G
  | relabel_trans {m n p : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin p) (G : KTGExpr m) :
      KTGRel (.relabel (e₁.trans e₂) G) (.relabel e₂ (.relabel e₁ G))
  | twist_zero {m : ℕ} (e : Fin m) (G : KTGExpr m) : KTGRel (.twist e 0 G) G
  | twist_add {m : ℕ} (e : Fin m) (k₁ k₂ : ℤ) (G : KTGExpr m) :
      KTGRel (.twist e k₁ (.twist e k₂ G)) (.twist e (k₁ + k₂) G)
  | theta_twist (f₀ f₁ f₂ : ℤ) :
      KTGRel (.twist 0 f₀ (.twist 1 f₁ (.twist 2 f₂ (.theta 0 0 0)))) (.theta f₀ f₁ f₂)
  | braid_cancel_pos {m : ℕ} (i j : Fin m) (G : KTGExpr m) :
      KTGRel (.braidMove true i j (.braidMove false i j G)) G
  | braid_cancel_neg {m : ℕ} (i j : Fin m) (G : KTGExpr m) :
      KTGRel (.braidMove false i j (.braidMove true i j G)) G
  | assoc_cancel_pos {m : ℕ} (site : AssocSite m) (G : KTGExpr m) :
      KTGRel (.assocMove true site (.assocMove false site G)) G
  | assoc_cancel_neg {m : ℕ} (site : AssocSite m) (G : KTGExpr m) :
      KTGRel (.assocMove false site (.assocMove true site G)) G
  | pentagon (G : KTGExpr 4) :
      KTGRel
        (.assocMove true (.slice 1 (by decide) 1)
          (.assocMove true (.double 1) (.assocMove true (.slice 0 (by decide) 1) G)))
        (.assocMove true (.double 2) (.assocMove true (.double 0) G))
  | hexagon_pos (G : KTGExpr 2) :
      KTGRel (.edgeUnzip 0 (.braidMove true 0 1 G))
        (.assocMove true (.slice 0 (by decide) InfinitesimalBraidedTower.cyc312)
          (.braidMove true 0 2
            (.assocMove false (.slice 0 (by decide) InfinitesimalBraidedTower.swap12)
              (.braidMove true 1 2
                (.assocMove true (.slice 0 (by decide) 1) (.edgeUnzip 0 G))))))
  | hexagon_neg (G : KTGExpr 2) :
      KTGRel (.edgeUnzip 0 (.braidMove false 0 1 G))
        (.assocMove true (.slice 0 (by decide) InfinitesimalBraidedTower.cyc312)
          (.braidMove false 0 2
            (.assocMove false (.slice 0 (by decide) InfinitesimalBraidedTower.swap12)
              (.braidMove false 1 2
                (.assocMove true (.slice 0 (by decide) 1) (.edgeUnzip 0 G))))))
  | unzip_twist_pos {m : ℕ} (i : Fin m) (G : KTGExpr m) :
      KTGRel (.edgeUnzip i (.twist i 1 G))
        (.twist i.castSucc 1 (.twist i.succ 1
          (.braidMove true i.castSucc i.succ
            (.braidMove true i.castSucc i.succ (.edgeUnzip i G)))))
  | unzip_twist_neg {m : ℕ} (i : Fin m) (G : KTGExpr m) :
      KTGRel (.edgeUnzip i (.twist i (-1) G))
        (.twist i.castSucc (-1) (.twist i.succ (-1)
          (.braidMove false i.castSucc i.succ
            (.braidMove false i.castSucc i.succ (.edgeUnzip i G)))))
  | delete_twist {m : ℕ} (i : Fin (m + 1)) (k : ℤ) (G : KTGExpr (m + 1)) :
      KTGRel (.edgeDelete i (.twist i k G)) (.edgeDelete i G)
  | delete_assoc (i : Fin 3) (G : KTGExpr 3) :
      KTGRel (.edgeDelete i (.assocMove true (.slice 0 (by decide) 1) G)) (.edgeDelete i G)
  | triangle_theta : KTGRel (.triangle 0 (.theta 0 0 0)) .tetrahedron
  | connectedSum_assoc {m₁ m₂ m₃ : ℕ}
      (e₁ : Fin (m₁ + 1)) (e₂ : Fin (m₂ + 1)) (e₃ : Fin (m₃ + 1))
      (G₁ : KTGExpr (m₁ + 1)) (G₂ : KTGExpr (m₂ + 1)) (G₃ : KTGExpr (m₃ + 1)) :
      KTGRel
        (.relabel (finConnSumAssocEquiv m₁ m₂ m₃)
          (.connectedSum ⟨e₁.val, by omega⟩ e₃ (.connectedSum e₁ e₂ G₁ G₂) G₃))
        (.connectedSum e₁ ⟨e₂.val, by omega⟩ G₁ (.connectedSum e₂ e₃ G₂ G₃))
  | connectedSum_unknot_left {m : ℕ} (e : Fin (m + 1)) (G : KTGExpr (m + 1)) :
      KTGRel (.relabel (finZeroAddSuccEquiv m) (.connectedSum 0 e (.unknot 0) G)) G
  | connectedSum_unknot_right {m : ℕ} (e : Fin (m + 1)) (G : KTGExpr (m + 1)) :
      KTGRel (.connectedSum e 0 G (.unknot 0)) G
  | disjointUnion_assoc {m₁ m₂ m₃ : ℕ} (G₁ : KTGExpr m₁) (G₂ : KTGExpr m₂) (G₃ : KTGExpr m₃) :
      KTGRel
        (.relabel (finAddAssocEquiv m₁ m₂ m₃) (.disjointUnion (.disjointUnion G₁ G₂) G₃))
        (.disjointUnion G₁ (.disjointUnion G₂ G₃))

/-- The type of $m$-strand framed knotted trivalent graphs modulo KTG equivalence. -/
abbrev KTG (m : ℕ) : Type := Quot (@KTGRel m)

/-- Connected-sum splicing operations on formal series over a `StrandTower k`. -/
structure StrandSplicing {k : Type*} [CommRing k] [Algebra ℚ k] (T : StrandTower k) where
  /-- Edge-indexed connected-sum splicing map on formal series. -/
  op : ∀ {m₁ m₂ : ℕ}, Fin (m₁ + 1) → Fin (m₂ + 1) →
    FormalSeries (T.Alg (m₁ + 1)) → FormalSeries (T.Alg (m₂ + 1)) →
    FormalSeries (T.Alg (m₁ + m₂ + 1))
  orderGe : ∀ {m₁ m₂ : ℕ} (e₁ : Fin (m₁ + 1)) (e₂ : Fin (m₂ + 1)) {n₁ n₂ : ℕ}
    {f : FormalSeries (T.Alg (m₁ + 1))} {g : FormalSeries (T.Alg (m₂ + 1))},
    f.HasOrderGe n₁ → g.HasOrderGe n₂ → (op e₁ e₂ f g).HasOrderGe (n₁ + n₂)
  unknot_left : ∀ {m : ℕ} (e : Fin (m + 1)) (f : FormalSeries (T.Alg (m + 1))),
    FormalSeries.map (T.reindex (finZeroAddSuccEquiv m)) (op (m₁ := 0) (m₂ := m) 0 e 1 f) = f
  unknot_right : ∀ {m : ℕ} (e : Fin (m + 1)) (f : FormalSeries (T.Alg (m + 1))),
    op (m₁ := m) (m₂ := 0) e 0 f 1 = f
  assoc : ∀ {m₁ m₂ m₃ : ℕ} (e₁ : Fin (m₁ + 1)) (e₂ : Fin (m₂ + 1)) (e₃ : Fin (m₃ + 1))
    (f : FormalSeries (T.Alg (m₁ + 1))) (g : FormalSeries (T.Alg (m₂ + 1)))
    (h : FormalSeries (T.Alg (m₃ + 1))),
    FormalSeries.map (T.reindex (finConnSumAssocEquiv m₁ m₂ m₃))
        (op ⟨e₁.val, by omega⟩ e₃ (op e₁ e₂ f g) h) =
      op e₁ ⟨e₂.val, by omega⟩ f (op e₂ e₃ g h)

/-- Evaluation data for the combinatorial Kontsevich integral over `T`. -/
structure KontsevichTarget {k : Type*} [CommRing k] [Algebra ℚ k]
    (T : InfinitesimalBraidedTower k) where
  /-- Chosen Drinfeld associator in `T`. -/
  assoc : DrinfeldAssociator T
  /-- Value assigned to the 0-framed theta graph $\Theta_{0, 0, 0}$. -/
  thetaVal : FormalSeries (T.Alg 3)
  thetaVal_coeff_zero : thetaVal.coeff 0 = 1
  /-- Value assigned to the tetrahedron graph $K_4$. -/
  tetraVal : FormalSeries (T.Alg 6)
  tetraVal_coeff_zero : tetraVal.coeff 0 = 1
  /-- Connected-sum splicing data on `T.toStrandTower`. -/
  connSum : StrandSplicing T.toStrandTower
  /-- Vertex-indexed triangle-expansion ring homomorphisms. -/
  triOp : ∀ {m : ℕ}, ℕ → FormalSeries (T.Alg m) →+* FormalSeries (T.Alg (m + 3))
  triOp_orderGe : ∀ {m : ℕ} (v : ℕ) {n : ℕ} {f : FormalSeries (T.Alg m)},
    f.HasOrderGe n → (triOp v f).HasOrderGe n
  triOp_theta : triOp 0 thetaVal = tetraVal

namespace KontsevichTarget
variable {k : Type*} [CommRing k] [Algebra ℚ k] {T : InfinitesimalBraidedTower k}
/-- Framing twist factor $\exp(\frac{c}{2} h t_{ee})$ on strand `e`. -/
@[expose] def twistFactor (_ : KontsevichTarget T) {m : ℕ} (e : Fin m) (c : ℤ) :
    FormalSeries (T.Alg m) := FormalSeries.exp (((c : ℚ) / 2) • T.chord e e)
/-- Positive braid half-twist factor $\exp(\frac{1}{2} h t_{ij})$. -/
@[expose] def braidPos (_ : KontsevichTarget T) {m : ℕ} (i j : Fin m) :
    FormalSeries (T.Alg m) := FormalSeries.exp ((1 / 2 : ℚ) • T.chord i j)
/-- Negative braid half-twist factor $\exp(-\frac{1}{2} h t_{ij})$. -/
@[expose] def braidNeg (_ : KontsevichTarget T) {m : ℕ} (i j : Fin m) :
    FormalSeries (T.Alg m) := FormalSeries.exp (-(1 / 2 : ℚ) • T.chord i j)
lemma twistFactor_zero (K : KontsevichTarget T) {m : ℕ} (e : Fin m) :
    K.twistFactor e 0 = 1 := by simp [twistFactor, FormalSeries.exp_zero]
lemma twistFactor_add (K : KontsevichTarget T) {m : ℕ} (e : Fin m) (c₁ c₂ : ℤ) :
    K.twistFactor e c₁ * K.twistFactor e c₂ = K.twistFactor e (c₁ + c₂) := by
  unfold twistFactor; rw [← FormalSeries.exp_add_of_commute]
  · rw [← add_smul]; congr 2; push_cast; ring
  · exact ((Commute.refl (T.chord e e)).smul_right _).smul_left _
lemma braidPos_mul_neg (K : KontsevichTarget T) {m : ℕ} (i j : Fin m) :
    K.braidPos i j * K.braidNeg i j = 1 := by
  simpa [braidPos, braidNeg, neg_smul] using
    FormalSeries.exp_mul_exp_neg ((1 / 2 : ℚ) • T.chord i j)
lemma braidNeg_mul_pos (K : KontsevichTarget T) {m : ℕ} (i j : Fin m) :
    K.braidNeg i j * K.braidPos i j = 1 := by
  simpa [braidPos, braidNeg, neg_smul] using
    FormalSeries.exp_neg_mul_exp ((1 / 2 : ℚ) • T.chord i j)
/-- Evaluation of a positive or inverse associator move at an `AssocSite m`. -/
@[expose] def evalAssocSite (K : KontsevichTarget T) (pos : Bool) :
    ∀ {m : ℕ}, AssocSite m → FormalSeries (T.Alg m)
  | m, .slice r hk σ =>
    let tail := m - (r + 3)
    have hm : r + (3 + tail) = m := by omega
    let base := FormalSeries.map (T.perm σ) (if pos then K.assoc.phi else K.assoc.phiInv)
    FormalSeries.map (T.reindex (Fin.castOrderIso hm).toEquiv)
      (T.tensorSeries (1 : FormalSeries (T.Alg r))
        (T.tensorSeries base (1 : FormalSeries (T.Alg tail))))
  | _, .double d =>
    FormalSeries.map (T.double d) (if pos then K.assoc.phi else K.assoc.phiInv)

private lemma evalAssocSite_slice_zero_three (K : KontsevichTarget T)
    (pos : Bool) (σ : Equiv.Perm (Fin 3)) :
    K.evalAssocSite pos (.slice (m := 3) 0 (by decide) σ) =
      FormalSeries.map (T.perm σ) (if pos then K.assoc.phi else K.assoc.phiInv) := by
  simp only [evalAssocSite]
  have heq : (Fin.castOrderIso (by omega : 0 + (3 + (3 - (0 + 3))) = 3)).toEquiv =
      (Fin.castOrderIso (Nat.zero_add 3)).toEquiv := by ext i; rfl
  rw [heq, T.tensorSeries_one_right, T.tensorSeries_one_left]
private lemma evalAssocSite_slice_zero_four (K : KontsevichTarget T)
    (pos : Bool) (σ : Equiv.Perm (Fin 3)) :
    K.evalAssocSite pos (.slice (m := 4) 0 (by decide) σ) =
      T.tensorSeries (m₁ := 3) (m₂ := 1)
        (FormalSeries.map (T.perm σ) (if pos then K.assoc.phi else K.assoc.phiInv)) 1 := by
  simp only [evalAssocSite]
  have heq : (Fin.castOrderIso (by omega : 0 + (3 + (4 - (0 + 3))) = 4)).toEquiv =
      (Fin.castOrderIso (Nat.zero_add (3 + 1))).toEquiv := by ext i; rfl
  rw [heq, T.tensorSeries_one_left]
private lemma evalAssocSite_slice_one_four (K : KontsevichTarget T)
    (pos : Bool) (σ : Equiv.Perm (Fin 3)) :
    K.evalAssocSite pos (.slice (m := 4) 1 (by decide) σ) =
      T.tensorSeries (m₁ := 1) (m₂ := 3) 1
        (FormalSeries.map (T.perm σ) (if pos then K.assoc.phi else K.assoc.phiInv)) := by
  simp only [evalAssocSite]; rw [T.tensorSeries_one_right]
  have hid : (Fin.castOrderIso (by omega : 1 + (3 + 0) = 4)).toEquiv = Equiv.refl (Fin 4) := by
    ext i; rfl
  rw [hid, T.reindex_refl, FormalSeries.map_id]
private lemma evalAssocSite_cancel (K : KontsevichTarget T) {m : ℕ} (b : Bool)
    (site : AssocSite m) : K.evalAssocSite b site * K.evalAssocSite (!b) site = 1 := by
  have hmul : (if b then K.assoc.phi else K.assoc.phiInv) *
      (if !b then K.assoc.phi else K.assoc.phiInv) = 1 := by
    cases b <;> simp [K.assoc.mul_inv, K.assoc.inv_mul]
  cases site with
  | slice r hk σ =>
    simp only [evalAssocSite]
    rw [← map_mul, ← T.tensorSeries_mul, ← T.tensorSeries_mul, ← map_mul, hmul,
      one_mul, one_mul, map_one, T.tensorSeries_one_one, T.tensorSeries_one_one, map_one]
  | double d => simp only [evalAssocSite]; rw [← map_mul, hmul, map_one]
lemma evalAssocSite_mul_inv (K : KontsevichTarget T) {m : ℕ} (site : AssocSite m) :
    K.evalAssocSite true site * K.evalAssocSite false site = 1 := evalAssocSite_cancel K true site
lemma evalAssocSite_inv_mul (K : KontsevichTarget T) {m : ℕ} (site : AssocSite m) :
    K.evalAssocSite false site * K.evalAssocSite true site = 1 := evalAssocSite_cancel K false site
private lemma exp_chord_02_eq (T : InfinitesimalBraidedTower k) (q : ℚ) :
    FormalSeries.exp (q • T.chord (m := 3) 0 2) =
      FormalSeries.map (T.perm InfinitesimalBraidedTower.swap12)
        (T.tensorSeries (m₁ := 2) (m₂ := 1) (FormalSeries.exp (q • T.chord 0 1)) 1) := by
  rw [T.tensorSeries_exp_one, T.tensor_qsmul_left, T.tensor_chord_left,
    FormalSeries.map_exp_of_qsmul _ (T.perm_qsmul _), T.perm_qsmul]
  simp only [InfinitesimalBraidedTower.perm_chord, InfinitesimalBraidedTower.swap12]; rfl
private lemma exp_chord_12_eq (T : InfinitesimalBraidedTower k) (q : ℚ) :
    FormalSeries.exp (q • T.chord (m := 3) 1 2) =
      T.tensorSeries (m₁ := 1) (m₂ := 2) 1 (FormalSeries.exp (q • T.chord 0 1)) := by
  rw [T.one_tensorSeries_exp, T.tensor_qsmul_right, T.tensor_chord_right]; rfl
private lemma double_exp_self_chord (T : InfinitesimalBraidedTower k) {m : ℕ} (i : Fin m)
    (q : ℚ) :
    FormalSeries.map (T.double i) (FormalSeries.exp (q • T.chord i i)) =
      FormalSeries.exp (q • T.chord i.castSucc i.castSucc) *
        FormalSeries.exp (q • T.chord i.succ i.succ) *
        FormalSeries.exp (q • T.chord i.castSucc i.succ) *
        FormalSeries.exp (q • T.chord i.castSucc i.succ) := by
  rw [FormalSeries.map_exp_of_qsmul (T.double i) (T.double_qsmul i),
    T.double_qsmul i, T.double_chord_self, T.chord_symm i.succ i.castSucc]
  have hc1 := ((T.chord_self_comm i.castSucc i.succ i.succ).smul_left q).smul_right q
  have hc2 := Commute.add_left
    (((T.chord_self_comm i.castSucc i.castSucc i.succ).smul_left q).smul_right q)
    (((T.chord_self_comm i.succ i.castSucc i.succ).smul_left q).smul_right q)
  have hc3 := Commute.add_left hc2 (((Commute.refl _).smul_left q).smul_right q)
  rw [show q • (T.chord i.castSucc i.castSucc + T.chord i.castSucc i.succ +
      T.chord i.castSucc i.succ + T.chord i.succ i.succ) =
      ((q • T.chord i.castSucc i.castSucc + q • T.chord i.succ i.succ) +
        q • T.chord i.castSucc i.succ) + q • T.chord i.castSucc i.succ by
      simp only [smul_add]; abel,
    FormalSeries.exp_add_of_commute hc3, FormalSeries.exp_add_of_commute hc2,
    FormalSeries.exp_add_of_commute hc1]

private lemma delete_twistFactor (K : KontsevichTarget T) {m : ℕ} (i : Fin (m + 1)) (c : ℤ) :
    FormalSeries.map (T.delete i) (K.twistFactor i c) = 1 := by
  unfold twistFactor
  rw [FormalSeries.map_exp_of_qsmul (T.delete i) (T.delete_qsmul i),
    T.delete_qsmul i, T.delete_chord_self, smul_zero, FormalSeries.exp_zero]

end KontsevichTarget

section KontsevichIntegral

variable {k : Type*} [CommRing k] [Algebra ℚ k] {T : InfinitesimalBraidedTower k}
  (K : KontsevichTarget T)

/-- The combinatorial Kontsevich integral $Z_K : \mathrm{KTGExpr}(m) \to \mathrm{Alg}(m)[[h]]$. -/
@[expose] def kontsevichIntegralExpr : ∀ {m : ℕ}, KTGExpr m → FormalSeries (T.Alg m)
  | _, .unknot f => K.twistFactor 0 f
  | _, .theta f₀ f₁ f₂ =>
    K.twistFactor 0 f₀ * K.twistFactor 1 f₁ * K.twistFactor 2 f₂ * K.thetaVal
  | _, .tetrahedron => K.tetraVal
  | _, .relabel e G => FormalSeries.map (T.reindex e) (kontsevichIntegralExpr G)
  | _, .twist e c G => K.twistFactor e c * kontsevichIntegralExpr G
  | _, .disjointUnion G₁ G₂ =>
    T.tensorSeries (kontsevichIntegralExpr G₁) (kontsevichIntegralExpr G₂)
  | _, .connectedSum e₁ e₂ G₁ G₂ =>
    K.connSum.op e₁ e₂ (kontsevichIntegralExpr G₁) (kontsevichIntegralExpr G₂)
  | _, .edgeDelete e G => FormalSeries.map (T.delete e) (kontsevichIntegralExpr G)
  | _, .edgeUnzip e G => FormalSeries.map (T.double e) (kontsevichIntegralExpr G)
  | _, .triangle v G => K.triOp v (kontsevichIntegralExpr G)
  | _, .assocMove pos site G => K.evalAssocSite pos site * kontsevichIntegralExpr G
  | _, .braidMove true i j G => K.braidPos i j * kontsevichIntegralExpr G
  | _, .braidMove false i j G => K.braidNeg i j * kontsevichIntegralExpr G

/-- Invariance of the combinatorial Kontsevich integral under `KTGRel`. -/
theorem kontsevichIntegral_respects_ktgRel {m : ℕ} {G₁ G₂ : KTGExpr m} (h : KTGRel G₁ G₂) :
    kontsevichIntegralExpr K G₁ = kontsevichIntegralExpr K G₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | relabel_congr _ _ ih => simp [kontsevichIntegralExpr, ih]
  | twist_congr _ _ _ ih => simp [kontsevichIntegralExpr, ih]
  | disjointUnion_congr _ _ ih₁ ih₂ => simp [kontsevichIntegralExpr, ih₁, ih₂]
  | connectedSum_congr _ _ _ _ ih₁ ih₂ => simp [kontsevichIntegralExpr, ih₁, ih₂]
  | edgeDelete_congr _ _ ih => simp [kontsevichIntegralExpr, ih]
  | edgeUnzip_congr _ _ ih => simp [kontsevichIntegralExpr, ih]
  | triangle_congr _ _ ih => simp [kontsevichIntegralExpr, ih]
  | assocMove_congr _ _ _ ih => simp [kontsevichIntegralExpr, ih]
  | braidMove_congr pos _ _ _ ih => cases pos <;> simp [kontsevichIntegralExpr, ih]
  | relabel_refl => simp [kontsevichIntegralExpr, T.reindex_refl, FormalSeries.map_id]
  | relabel_trans => simp [kontsevichIntegralExpr, T.reindex_trans, FormalSeries.map_comp]
  | twist_zero => simp [kontsevichIntegralExpr, KontsevichTarget.twistFactor_zero]
  | twist_add => simp [kontsevichIntegralExpr, ← mul_assoc, KontsevichTarget.twistFactor_add]
  | theta_twist => simp [kontsevichIntegralExpr, KontsevichTarget.twistFactor_zero, mul_assoc]
  | braid_cancel_pos =>
    simp [kontsevichIntegralExpr, ← mul_assoc, KontsevichTarget.braidPos_mul_neg]
  | braid_cancel_neg =>
    simp [kontsevichIntegralExpr, ← mul_assoc, KontsevichTarget.braidNeg_mul_pos]
  | assoc_cancel_pos =>
    simp [kontsevichIntegralExpr, ← mul_assoc, KontsevichTarget.evalAssocSite_mul_inv]
  | assoc_cancel_neg =>
    simp [kontsevichIntegralExpr, ← mul_assoc, KontsevichTarget.evalAssocSite_inv_mul]
  | pentagon =>
    simp only [kontsevichIntegralExpr, ← mul_assoc]; congr 1
    rw [KontsevichTarget.evalAssocSite_slice_one_four,
      KontsevichTarget.evalAssocSite_slice_zero_four]
    simp only [KontsevichTarget.evalAssocSite, ↓reduceIte, T.perm_one, FormalSeries.map_id]
    exact K.assoc.pentagon
  | hexagon_pos =>
    simp only [kontsevichIntegralExpr, map_mul, ← mul_assoc]; congr 1
    simp only [KontsevichTarget.evalAssocSite_slice_zero_three, ↓reduceIte, Bool.false_eq_true,
      T.perm_one, FormalSeries.map_id]
    have h02 : K.braidPos (m := 3) 0 2 = FormalSeries.map
        (T.perm InfinitesimalBraidedTower.swap12)
        (T.tensorSeries (m₁ := 2) (m₂ := 1) T.RMatrix 1) :=
      KontsevichTarget.exp_chord_02_eq T (1 / 2)
    have h12 : K.braidPos (m := 3) 1 2 = T.tensorSeries (m₁ := 1) (m₂ := 2) 1 T.RMatrix :=
      KontsevichTarget.exp_chord_12_eq T (1 / 2)
    rw [show K.braidPos (m := 2) 0 1 = T.RMatrix from rfl, h02, h12, K.assoc.hexagon_pos]
  | hexagon_neg =>
    simp only [kontsevichIntegralExpr, map_mul, ← mul_assoc]; congr 1
    simp only [KontsevichTarget.evalAssocSite_slice_zero_three, ↓reduceIte, Bool.false_eq_true,
      T.perm_one, FormalSeries.map_id]
    have h02 : K.braidNeg (m := 3) 0 2 = FormalSeries.map
        (T.perm InfinitesimalBraidedTower.swap12)
        (T.tensorSeries (m₁ := 2) (m₂ := 1) T.RMatrixInv 1) := by
      simpa [KontsevichTarget.braidNeg, InfinitesimalBraidedTower.RMatrixInv, neg_smul] using
        KontsevichTarget.exp_chord_02_eq T (-(1 / 2))
    have h12 : K.braidNeg (m := 3) 1 2 = T.tensorSeries (m₁ := 1) (m₂ := 2) 1 T.RMatrixInv := by
      simpa [KontsevichTarget.braidNeg, InfinitesimalBraidedTower.RMatrixInv, neg_smul] using
        KontsevichTarget.exp_chord_12_eq T (-(1 / 2))
    rw [show K.braidNeg (m := 2) 0 1 = T.RMatrixInv from rfl, h02, h12, K.assoc.hexagon_neg]
  | unzip_twist_pos i =>
    simp only [kontsevichIntegralExpr, map_mul, ← mul_assoc]; congr 1
    simpa [KontsevichTarget.twistFactor, KontsevichTarget.braidPos] using
      KontsevichTarget.double_exp_self_chord T i (1 / 2)
  | unzip_twist_neg i =>
    simp only [kontsevichIntegralExpr, map_mul, ← mul_assoc]; congr 1
    simpa [KontsevichTarget.twistFactor, KontsevichTarget.braidNeg, neg_div, neg_smul] using
      KontsevichTarget.double_exp_self_chord T i (-(1 / 2))
  | delete_twist =>
    simp only [kontsevichIntegralExpr, map_mul, KontsevichTarget.delete_twistFactor, one_mul]
  | delete_assoc i =>
    simp only [kontsevichIntegralExpr, map_mul, KontsevichTarget.evalAssocSite_slice_zero_three,
      ↓reduceIte, T.perm_one, FormalSeries.map_id, K.assoc.counit i, one_mul]
  | triangle_theta =>
    simp [kontsevichIntegralExpr, KontsevichTarget.twistFactor_zero, K.triOp_theta]
  | connectedSum_assoc e₁ e₂ e₃ G₁ G₂ G₃ =>
    simpa [kontsevichIntegralExpr] using K.connSum.assoc e₁ e₂ e₃
      (kontsevichIntegralExpr K G₁) (kontsevichIntegralExpr K G₂) (kontsevichIntegralExpr K G₃)
  | connectedSum_unknot_left e G =>
    simpa [kontsevichIntegralExpr, KontsevichTarget.twistFactor_zero] using
      K.connSum.unknot_left e (kontsevichIntegralExpr K G)
  | connectedSum_unknot_right e G =>
    simpa [kontsevichIntegralExpr, KontsevichTarget.twistFactor_zero] using
      K.connSum.unknot_right e (kontsevichIntegralExpr K G)
  | disjointUnion_assoc G₁ G₂ G₃ =>
    simpa [kontsevichIntegralExpr, finAddAssocEquiv] using
      T.tensorSeries_assoc (kontsevichIntegralExpr K G₁)
        (kontsevichIntegralExpr K G₂) (kontsevichIntegralExpr K G₃)

/-- The combinatorial Kontsevich integral descended to `KTG m → FormalSeries (T.Alg m)`. -/
@[expose] def kontsevichIntegral (m : ℕ) : KTG m → FormalSeries (T.Alg m) :=
  Quot.lift (kontsevichIntegralExpr K) (fun _ _ h => kontsevichIntegral_respects_ktgRel K h)

lemma kontsevichIntegral_twist {m : ℕ} (e : Fin m) (c : ℤ) (G : KTGExpr m) :
    kontsevichIntegral K m (Quot.mk KTGRel (.twist e c G)) =
      K.twistFactor e c * kontsevichIntegral K m (Quot.mk KTGRel G) := rfl
lemma kontsevichIntegral_disjointUnion {m₁ m₂ : ℕ} (G₁ : KTGExpr m₁) (G₂ : KTGExpr m₂) :
    kontsevichIntegral K (m₁ + m₂) (Quot.mk KTGRel (.disjointUnion G₁ G₂)) =
      T.tensorSeries (kontsevichIntegral K m₁ (Quot.mk KTGRel G₁))
        (kontsevichIntegral K m₂ (Quot.mk KTGRel G₂)) := rfl
lemma kontsevichIntegral_connectedSum {m₁ m₂ : ℕ} (e₁ : Fin (m₁ + 1)) (e₂ : Fin (m₂ + 1))
    (G₁ : KTGExpr (m₁ + 1)) (G₂ : KTGExpr (m₂ + 1)) :
    kontsevichIntegral K (m₁ + m₂ + 1) (Quot.mk KTGRel (.connectedSum e₁ e₂ G₁ G₂)) =
      K.connSum.op e₁ e₂ (kontsevichIntegral K (m₁ + 1) (Quot.mk KTGRel G₁))
        (kontsevichIntegral K (m₂ + 1) (Quot.mk KTGRel G₂)) := rfl
lemma kontsevichIntegral_edgeDelete {m : ℕ} (e : Fin (m + 1)) (G : KTGExpr (m + 1)) :
    kontsevichIntegral K m (Quot.mk KTGRel (.edgeDelete e G)) =
      FormalSeries.map (T.delete e) (kontsevichIntegral K (m + 1) (Quot.mk KTGRel G)) := rfl
lemma kontsevichIntegral_edgeUnzip {m : ℕ} (e : Fin m) (G : KTGExpr m) :
    kontsevichIntegral K (m + 1) (Quot.mk KTGRel (.edgeUnzip e G)) =
      FormalSeries.map (T.double e) (kontsevichIntegral K m (Quot.mk KTGRel G)) := rfl
lemma kontsevichIntegral_assocMove {m : ℕ} (pos : Bool) (site : AssocSite m) (G : KTGExpr m) :
    kontsevichIntegral K m (Quot.mk KTGRel (.assocMove pos site G)) =
      K.evalAssocSite pos site * kontsevichIntegral K m (Quot.mk KTGRel G) := rfl
lemma kontsevichIntegral_braidMove_pos {m : ℕ} (i j : Fin m) (G : KTGExpr m) :
    kontsevichIntegral K m (Quot.mk KTGRel (.braidMove true i j G)) =
      K.braidPos i j * kontsevichIntegral K m (Quot.mk KTGRel G) := rfl

/-! ## Section 4: Universal Finite-Type (Vassiliev) Invariants and
Quantum Lie Specialization -/

/-- Recursive Vassiliev singularization of an $m$-strand KTG expression along `sites`. -/
@[expose] def singularize {m : ℕ} :
    ∀ n : ℕ, (Fin n → Fin m × Fin m) → KTGExpr m → FormalSeries (T.Alg m)
  | 0, _, G => kontsevichIntegralExpr K G
  | n + 1, sites, G =>
    singularize n (fun r => sites r.castSucc)
        (.braidMove true (sites (Fin.last n)).1 (sites (Fin.last n)).2 G) -
      singularize n (fun r => sites r.castSucc)
        (.braidMove false (sites (Fin.last n)).1 (sites (Fin.last n)).2 G)

/-- Closed-form expression for $n$-fold Vassiliev singularization. -/
lemma singularize_eq_prod_mul {m : ℕ} (n : ℕ) (sites : Fin n → Fin m × Fin m) (G : KTGExpr m) :
    singularize K n sites G =
      (List.ofFn fun r : Fin n =>
        K.braidPos (sites r).1 (sites r).2 - K.braidNeg (sites r).1 (sites r).2).prod *
        kontsevichIntegralExpr K G := by
  induction n generalizing G with
  | zero => simp [singularize]
  | succ n ih =>
    rw [singularize, ih, ih]
    simp only [kontsevichIntegralExpr, List.ofFn_succ', List.prod_concat]
    rw [← mul_sub, ← sub_mul, ← mul_assoc]

lemma braidDiff_hasOrderGe_one {m : ℕ} (i j : Fin m) :
    (K.braidPos i j - K.braidNeg i j).HasOrderGe 1 := by
  simpa [KontsevichTarget.braidPos, KontsevichTarget.braidNeg, neg_smul] using
    FormalSeries.exp_sub_exp_neg_orderGe_one ((1 / 2 : ℚ) • T.chord i j)

lemma braidDiff_coeff_one {m : ℕ} (i j : Fin m) :
    (K.braidPos i j - K.braidNeg i j).coeff 1 = T.chord i j := by
  simp only [KontsevichTarget.braidPos, KontsevichTarget.braidNeg, neg_smul]
  rw [FormalSeries.exp_sub_exp_neg_coeff_one, ← add_smul]; norm_num

lemma braidDiff_prod_hasOrderGe {m : ℕ} (n : ℕ) (sites : Fin n → Fin m × Fin m) :
    (List.ofFn fun r : Fin n =>
      K.braidPos (sites r).1 (sites r).2 - K.braidNeg (sites r).1 (sites r).2).prod.HasOrderGe
        n := by
  induction n with
  | zero => exact FormalSeries.hasOrderGe_zero _
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    simpa [Nat.add_comm] using
      (braidDiff_hasOrderGe_one K (sites 0).1 (sites 0).2).mul (ih fun r => sites r.succ)

lemma braidDiff_prod_coeff {m : ℕ} (n : ℕ) (sites : Fin n → Fin m × Fin m) :
    (List.ofFn fun r : Fin n =>
      K.braidPos (sites r).1 (sites r).2 - K.braidNeg (sites r).1 (sites r).2).prod.coeff n =
      (List.ofFn fun r : Fin n => T.chord (sites r).1 (sites r).2).prod := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have hmul := FormalSeries.HasOrderGe.mul_coeff
      (braidDiff_hasOrderGe_one K (sites 0).1 (sites 0).2)
      (braidDiff_prod_hasOrderGe K n (fun r => sites r.succ))
    rw [Nat.add_comm 1 n] at hmul; rw [hmul, braidDiff_coeff_one, ih]

/-- Finite-type (Vassiliev) vanishing theorem. -/
theorem kontsevichIntegral_finiteType_vanishing {m : ℕ} (n : ℕ)
    (sites : Fin n → Fin m × Fin m) (G : KTGExpr m) :
    (singularize K n sites G).HasOrderGe n := by
  rw [singularize_eq_prod_mul]
  simpa using (braidDiff_prod_hasOrderGe K n sites).mul (FormalSeries.hasOrderGe_zero _)

/-- Leading-symbol universality theorem: degree-$n$ coefficient of the $n$-fold singularization
equals $\bigl(\prod_{r=0}^{n-1} t_{i_r j_r}\bigr) \cdot Z_K(G)_0$. -/
theorem kontsevichIntegral_leadingSymbol {m : ℕ} (n : ℕ)
    (sites : Fin n → Fin m × Fin m) (G : KTGExpr m) :
    (singularize K n sites G).coeff n =
      (List.ofFn fun r : Fin n => T.chord (sites r).1 (sites r).2).prod *
        (kontsevichIntegralExpr K G).coeff 0 := by
  rw [singularize_eq_prod_mul]
  have hmul := FormalSeries.HasOrderGe.mul_coeff (braidDiff_prod_hasOrderGe K n sites)
    (FormalSeries.hasOrderGe_zero (kontsevichIntegralExpr K G))
  simpa [braidDiff_prod_coeff] using hmul

end KontsevichIntegral

section MetricLieTower

variable {k L I : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [Fintype I] [DecidableEq I]

private lemma casimirTensor_eq {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i j : Fin m) :
    M.casimirTensor R i j =
      ∑ a : I, ∑ b : I, M.invMetric a b • (R.act i (M.basis a) * R.act j (M.basis b)) := rfl

private lemma inner_lie_antisymm (M : MetricLieAlgebra k L I) (a b : I) (x : L) :
    M.inner ⁅M.basis a, x⁆ (M.basis b) = - M.inner ⁅M.basis b, x⁆ (M.basis a) := by
  rw [M.inner_ad_inv, ← lie_skew (M.basis b) x, map_neg, LinearMap.neg_apply, neg_neg, M.inner_symm]

private lemma casimir_mul_eq {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i₁ j₁ i₂ j₂ : Fin m) :
    M.casimirTensor R i₁ j₁ * M.casimirTensor R i₂ j₂ =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, (M.invMetric a b * M.invMetric c d) •
        (R.act i₁ (M.basis a) * R.act j₁ (M.basis b) *
          (R.act i₂ (M.basis c) * R.act j₂ (M.basis d))) := by
  rw [casimirTensor_eq, casimirTensor_eq]
  simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  simp_rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

omit [DecidableEq I] in
private lemma sum4_swap {A : Type*} [AddCommMonoid A] (f : I → I → I → I → A) :
    ∑ c : I, ∑ d : I, ∑ a : I, ∑ b : I, f c d a b =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, f c d a b := by
  calc _ = ∑ q : I × I, ∑ p : I × I, f q.1 q.2 p.1 p.2 := by simp_rw [Fintype.sum_prod_type]
    _ = ∑ p : I × I, ∑ q : I × I, f q.1 q.2 p.1 p.2 := Finset.sum_comm
    _ = _ := by simp_rw [Fintype.sum_prod_type]

/-- Symmetry of the Casimir tensor $C_{ij} = C_{ji}$. -/
lemma casimirTensor_symm {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i j : Fin m) :
    M.casimirTensor R i j = M.casimirTensor R j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [casimirTensor_eq, casimirTensor_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [M.invMetric_symm a b, R.commute i j hij]

/-- Disjoint Casimir tensors $[C_{ij}, C_{ab}] = 0$ commute. -/
lemma casimirTensor_comm_disjoint {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i j a b : Fin m)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    Commute (M.casimirTensor R i j) (M.casimirTensor R a b) := by
  rw [commute_iff_eq, casimir_mul_eq, casimir_mul_eq, sum4_swap]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (M.invMetric x y) (M.invMetric u v)]; congr 1
  rw [mul_assoc, mul_assoc, ← mul_assoc (R.act j _), R.commute j a hja, mul_assoc,
    R.commute j b hjb, ← mul_assoc (R.act i _), R.commute i a hia, mul_assoc,
    ← mul_assoc (R.act i _), R.commute i b hib, mul_assoc]

/-- Quadratic Casimir centrality: $C_{ii}$ commutes with every strand-$i$ generator $\rho_i(x)$. -/
lemma casimirTensor_self_comm_act {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i : Fin m) (x : L) :
    Commute (M.casimirTensor R i i) (R.act i x) := by
  rw [commute_iff_eq, ← sub_eq_zero, casimirTensor_eq]
  have hdiff : (∑ a : I, ∑ b : I, M.invMetric a b • (R.act i (M.basis a) * R.act i (M.basis b))) *
      R.act i x - R.act i x *
      (∑ a : I, ∑ b : I, M.invMetric a b • (R.act i (M.basis a) * R.act i (M.basis b))) =
      ∑ a : I, ∑ b : I, M.invMetric a b • (R.act i (M.basis a) * R.act i ⁅M.basis b, x⁆ +
        R.act i ⁅M.basis a, x⁆ * R.act i (M.basis b)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1; rw [R.map_lie i (M.basis b) x, R.map_lie i (M.basis a) x]; noncomm_ring
  rw [hdiff]; simp_rw [smul_add, Finset.sum_add_distrib]
  have h1 : ∑ a : I, ∑ b : I, M.invMetric a b • (R.act i (M.basis a) * R.act i ⁅M.basis b, x⁆) =
      ∑ p : (I × I) × (I × I), (M.invMetric p.1.1 p.1.2 *
        (M.inner ⁅M.basis p.1.2, x⁆ (M.basis p.2.1) * M.invMetric p.2.1 p.2.2)) •
        (R.act i (M.basis p.1.1) * R.act i (M.basis p.2.2)) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [← M.completeness ⁅M.basis b, x⁆]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.smul_sum, Algebra.mul_smul_comm, smul_smul]
  have h2 : ∑ a : I, ∑ b : I, M.invMetric a b • (R.act i ⁅M.basis a, x⁆ * R.act i (M.basis b)) =
      ∑ p : (I × I) × (I × I), (M.invMetric p.1.1 p.1.2 *
        (M.inner ⁅M.basis p.1.1, x⁆ (M.basis p.2.1) * M.invMetric p.2.1 p.2.2)) •
        (R.act i (M.basis p.2.2) * R.act i (M.basis p.1.2)) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [← M.completeness ⁅M.basis a, x⁆]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.smul_sum, Algebra.smul_mul_assoc,
      smul_smul]
  rw [h1, h2]
  let σ : ((I × I) × (I × I)) ≃ ((I × I) × (I × I)) :=
    { toFun := fun x => ((x.2.2, x.2.1), (x.1.1, x.1.2))
      invFun := fun x => ((x.2.1, x.2.2), (x.1.2, x.1.1))
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv σ _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [σ, Equiv.coe_fn_mk]
  rw [M.invMetric_symm p.2.2 p.2.1, inner_lie_antisymm M p.2.1 p.1.1 x, ← add_smul]
  convert zero_smul k _; ring

/-- Quadratic Casimir centrality with respect to all Casimir tensors: $[C_{ii}, C_{ab}] = 0$. -/
lemma casimirTensor_self_comm {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i a b : Fin m) :
    Commute (M.casimirTensor R i i) (M.casimirTensor R a b) := by
  have hact : ∀ (s : Fin m) (x : L), Commute (M.casimirTensor R i i) (R.act s x) := by
    intro s x; by_cases hs : i = s
    · subst hs; exact casimirTensor_self_comm_act M R i x
    · rw [commute_iff_eq, casimirTensor_eq]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      congr 1; rw [mul_assoc, R.commute i s hs, ← mul_assoc, R.commute i s hs, mul_assoc]
  rw [casimirTensor_eq (i := a) (j := b)]
  exact Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ =>
    ((hact a (M.basis u)).mul_right (hact b (M.basis v))).smul_right _

private lemma casimir_sub_eq {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i₁ j₁ i₂ j₂ : Fin m) :
    M.casimirTensor R i₁ j₁ * M.casimirTensor R i₂ j₂ -
      M.casimirTensor R i₂ j₂ * M.casimirTensor R i₁ j₁ =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, (M.invMetric a b * M.invMetric c d) •
        (R.act i₁ (M.basis a) * R.act j₁ (M.basis b) *
          (R.act i₂ (M.basis c) * R.act j₂ (M.basis d)) -
         R.act i₂ (M.basis c) * R.act j₂ (M.basis d) *
          (R.act i₁ (M.basis a) * R.act j₁ (M.basis b))) := by
  rw [casimir_mul_eq, casimir_mul_eq]
  conv_lhs => arg 2; rw [sum4_swap]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mul_comm (M.invMetric c d) (M.invMetric a b), ← smul_sub]

/-- Infinitesimal braid (4T) relation for Casimir tensors of a metric Lie algebra. -/
theorem casimirTensor_fourT {A : Type*} [Ring A] [Algebra k A] {m : ℕ}
    (M : MetricLieAlgebra k L I) (R : MultiStrandRep k L A m) (i j l : Fin m)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Commute (M.casimirTensor R i j) (M.casimirTensor R i l + M.casimirTensor R j l) := by
  rw [commute_iff_eq, ← sub_eq_zero]
  have hsplit : M.casimirTensor R i j * (M.casimirTensor R i l + M.casimirTensor R j l) -
      (M.casimirTensor R i l + M.casimirTensor R j l) * M.casimirTensor R i j =
      (M.casimirTensor R i j * M.casimirTensor R i l -
        M.casimirTensor R i l * M.casimirTensor R i j) +
      (M.casimirTensor R i j * M.casimirTensor R j l -
        M.casimirTensor R j l * M.casimirTensor R i j) := by noncomm_ring
  rw [hsplit, casimir_sub_eq M R i j i l, casimir_sub_eq M R i j j l]
  have hL : ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, (M.invMetric a b * M.invMetric c d) •
      (R.act i (M.basis a) * R.act j (M.basis b) * (R.act i (M.basis c) * R.act l (M.basis d)) -
       R.act i (M.basis c) * R.act l (M.basis d) * (R.act i (M.basis a) * R.act j (M.basis b))) =
      ∑ y : ((I × I) × (I × I)) × (I × I),
        (M.invMetric y.1.1.1 y.1.1.2 * M.invMetric y.1.2.1 y.1.2.2 *
          (M.inner ⁅M.basis y.1.1.1, M.basis y.1.2.1⁆ (M.basis y.2.1) * M.invMetric y.2.1 y.2.2)) •
          (R.act i (M.basis y.2.2) * R.act j (M.basis y.1.1.2) * R.act l (M.basis y.1.2.2)) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have hc : R.act i (M.basis a) * R.act j (M.basis b) *
        (R.act i (M.basis c) * R.act l (M.basis d)) -
        R.act i (M.basis c) * R.act l (M.basis d) *
          (R.act i (M.basis a) * R.act j (M.basis b)) =
        R.act i ⁅M.basis a, M.basis c⁆ * R.act j (M.basis b) * R.act l (M.basis d) := by
      rw [R.map_lie i (M.basis a) (M.basis c)]
      have h1 : R.act i (M.basis a) * R.act j (M.basis b) *
          (R.act i (M.basis c) * R.act l (M.basis d)) = R.act i (M.basis a) *
          R.act i (M.basis c) * R.act j (M.basis b) * R.act l (M.basis d) := by
        rw [mul_assoc, ← mul_assoc (R.act j _), R.commute j i hij.symm,
          mul_assoc, mul_assoc, mul_assoc]
      have h2 : R.act i (M.basis c) * R.act l (M.basis d) *
          (R.act i (M.basis a) * R.act j (M.basis b)) = R.act i (M.basis c) *
          R.act i (M.basis a) * R.act j (M.basis b) * R.act l (M.basis d) := by
        rw [mul_assoc, ← mul_assoc (R.act l _), R.commute l i hil.symm, mul_assoc,
          R.commute l j hjl.symm, ← mul_assoc, ← mul_assoc]
      rw [h1, h2]; noncomm_ring
    rw [hc]; conv_lhs => rw [← M.completeness ⁅M.basis a, M.basis c⁆]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.smul_sum, Algebra.smul_mul_assoc,
      smul_smul, mul_assoc]
  have hR : ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, (M.invMetric a b * M.invMetric c d) •
      (R.act i (M.basis a) * R.act j (M.basis b) * (R.act j (M.basis c) * R.act l (M.basis d)) -
       R.act j (M.basis c) * R.act l (M.basis d) * (R.act i (M.basis a) * R.act j (M.basis b))) =
      ∑ y : ((I × I) × (I × I)) × (I × I),
        (M.invMetric y.1.1.1 y.1.1.2 * M.invMetric y.1.2.1 y.1.2.2 *
          (M.inner ⁅M.basis y.1.1.2, M.basis y.1.2.1⁆ (M.basis y.2.1) * M.invMetric y.2.1 y.2.2)) •
          (R.act i (M.basis y.1.1.1) * R.act j (M.basis y.2.2) * R.act l (M.basis y.1.2.2)) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have hc : R.act i (M.basis a) * R.act j (M.basis b) *
        (R.act j (M.basis c) * R.act l (M.basis d)) -
        R.act j (M.basis c) * R.act l (M.basis d) *
          (R.act i (M.basis a) * R.act j (M.basis b)) =
        R.act i (M.basis a) * R.act j ⁅M.basis b, M.basis c⁆ * R.act l (M.basis d) := by
      rw [R.map_lie j (M.basis b) (M.basis c)]
      have h1 : R.act i (M.basis a) * R.act j (M.basis b) *
          (R.act j (M.basis c) * R.act l (M.basis d)) = R.act i (M.basis a) *
          (R.act j (M.basis b) * R.act j (M.basis c)) * R.act l (M.basis d) := by noncomm_ring
      have h2 : R.act j (M.basis c) * R.act l (M.basis d) *
          (R.act i (M.basis a) * R.act j (M.basis b)) = R.act i (M.basis a) *
          (R.act j (M.basis c) * R.act j (M.basis b)) * R.act l (M.basis d) := by
        rw [mul_assoc, ← mul_assoc (R.act l _), R.commute l i hil.symm, mul_assoc,
          R.commute l j hjl.symm, ← mul_assoc (R.act j _), R.commute j i hij.symm,
          mul_assoc, mul_assoc, mul_assoc]
      rw [h1, h2]; noncomm_ring
    rw [hc]; conv_lhs => rw [← M.completeness ⁅M.basis b, M.basis c⁆]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_assoc]
  rw [hL, hR]
  let τ : (((I × I) × (I × I)) × (I × I)) ≃ (((I × I) × (I × I)) × (I × I)) :=
    { toFun := fun x => (((x.2.1, x.2.2), x.1.2), (x.1.1.2, x.1.1.1))
      invFun := fun x => (((x.2.2, x.2.1), x.1.2), (x.1.1.1, x.1.1.2))
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv τ _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [τ, Equiv.coe_fn_mk]
  rw [M.invMetric_symm x.1.1.2 x.1.1.1, inner_lie_antisymm M x.2.1 x.1.1.2 (M.basis x.1.2.1),
    ← add_smul]
  convert zero_smul k _; ring

variable [Algebra ℚ k]

/-- A tower of multi-strand representations of $M$ extending `StrandTower k`. -/
structure LieStrandTower (M : MetricLieAlgebra k L I) extends StrandTower k where
  /-- Multi-strand Lie algebra representation on `Alg m`. -/
  rep : ∀ m, MultiStrandRep k L (Alg m) m
  tensor_act_left : ∀ {m₁ m₂ : ℕ} (i : Fin m₁) (x : L),
    tensor ((rep m₁).act i x) (1 : Alg m₂) = (rep (m₁ + m₂)).act (Fin.castAdd m₂ i) x
  tensor_act_right : ∀ {m₁ m₂ : ℕ} (i : Fin m₂) (x : L),
    tensor (1 : Alg m₁) ((rep m₂).act i x) = (rep (m₁ + m₂)).act (Fin.natAdd m₁ i) x
  delete_act_self : ∀ {m : ℕ} (i : Fin (m + 1)) (x : L), delete i ((rep (m + 1)).act i x) = 0
  delete_act_succAbove : ∀ {m : ℕ} (i : Fin (m + 1)) (a : Fin m) (x : L),
    delete i ((rep (m + 1)).act (i.succAbove a) x) = (rep m).act a x
  double_act_ne : ∀ {m : ℕ} (i a : Fin m) (x : L), a ≠ i →
    double i ((rep m).act a x) = (rep (m + 1)).act (i.castSucc.succAbove a) x
  double_act_self : ∀ {m : ℕ} (i : Fin m) (x : L),
    double i ((rep m).act i x) = (rep (m + 1)).act i.castSucc x + (rep (m + 1)).act i.succ x
  reindex_act : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin m) (x : L),
    reindex e ((rep m).act i x) = (rep n).act (e i) x

/-- Every `LieStrandTower` over `M` canonically defines an `InfinitesimalBraidedTower` whose
chord generators are the Casimir tensors $t_{ij} = \Omega_{ij}$. -/
@[expose] def LieStrandTower.toInfinitesimalBraidedTower {M : MetricLieAlgebra k L I}
    (LT : LieStrandTower M) : InfinitesimalBraidedTower k where
  toStrandTower := LT.toStrandTower
  chord := fun {m} i j => M.casimirTensor (LT.rep m) i j
  chord_symm := fun i j => casimirTensor_symm M (LT.rep _) i j
  chord_comm_disjoint := fun i j a b _ _ hia hib hja hjb =>
    casimirTensor_comm_disjoint M (LT.rep _) i j a b hia hib hja hjb
  chord_fourT := fun i j l hij hil hjl => casimirTensor_fourT M (LT.rep _) i j l hij hil hjl
  chord_self_comm := fun i a b => casimirTensor_self_comm M (LT.rep _) i a b
  tensor_chord_left := fun {m₁ m₂} i j => by
    simp only [casimirTensor_eq, LT.tensor_sum_left]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [LT.tensor_smul_left, ← one_mul (1 : LT.Alg m₂), LT.tensor_mul,
      LT.tensor_act_left, LT.tensor_act_left]
  tensor_chord_right := fun {m₁ m₂} i j => by
    simp only [casimirTensor_eq, LT.tensor_sum_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [LT.tensor_smul_right, ← one_mul (1 : LT.Alg m₁), LT.tensor_mul,
      LT.tensor_act_right, LT.tensor_act_right]
  delete_chord_self := fun i j => by
    rw [casimirTensor_eq]; simp [map_sum, LT.delete_smul, map_mul, LT.delete_act_self]
  delete_chord_succAbove := fun i a b => by
    rw [casimirTensor_eq, casimirTensor_eq]
    simp [map_sum, LT.delete_smul, map_mul, LT.delete_act_succAbove]
  double_chord_ne := fun i a b ha hb => by
    rw [casimirTensor_eq, casimirTensor_eq]
    simp [map_sum, LT.double_smul, map_mul, LT.double_act_ne i a _ ha, LT.double_act_ne i b _ hb]
  double_chord_left := fun i b hb => by
    simp only [casimirTensor_eq, map_sum, LT.double_smul, map_mul, LT.double_act_self,
      LT.double_act_ne i b _ hb, add_mul, smul_add, Finset.sum_add_distrib]
  double_chord_self := fun i => by
    simp only [casimirTensor_eq, map_sum, LT.double_smul, map_mul, LT.double_act_self, mul_add,
      add_mul, smul_add, Finset.sum_add_distrib]; abel
  reindex_chord := fun e i j => by
    simp [casimirTensor_eq, map_sum, LT.reindex_smul, map_mul, LT.reindex_act]

/-- Quantum Lie specialization of a `KontsevichTarget`. -/
@[expose] def quantumLieTarget (M : MetricLieAlgebra k L I) (LT : LieStrandTower M)
    (cs : StrandSplicing LT.toStrandTower)
    (Φ : DrinfeldAssociator LT.toInfinitesimalBraidedTower) :
    KontsevichTarget LT.toInfinitesimalBraidedTower where
  assoc := Φ
  thetaVal := 1
  thetaVal_coeff_zero := rfl
  tetraVal := 1
  tetraVal_coeff_zero := rfl
  connSum := cs
  triOp := fun {m} _ => LT.toInfinitesimalBraidedTower.toStrandTower.tensorRight3Hom m
  triOp_orderGe := fun {m} _ {n} {_} hf =>
    LT.toInfinitesimalBraidedTower.toStrandTower.tensorRight3Hom_orderGe m n hf
  triOp_theta := LT.toInfinitesimalBraidedTower.tensorSeries_one_one

/-- Quantum Lie KTG invariant obtained by specializing the combinatorial Kontsevich integral
to `LT` and `Φ`. -/
@[expose] def quantumLieInvariant (M : MetricLieAlgebra k L I) (LT : LieStrandTower M)
    (cs : StrandSplicing LT.toStrandTower)
    (Φ : DrinfeldAssociator LT.toInfinitesimalBraidedTower) (m : ℕ) :
    KTG m → FormalSeries (LT.Alg m) :=
  kontsevichIntegral (quantumLieTarget M LT cs Φ) m

/-- The quantum Lie specialization of the Kontsevich integral is a finite-type invariant. -/
theorem quantumLieInvariant_finiteType_vanishing (M : MetricLieAlgebra k L I)
    (LT : LieStrandTower M) (cs : StrandSplicing LT.toStrandTower)
    (Φ : DrinfeldAssociator LT.toInfinitesimalBraidedTower)
    {m : ℕ} (n : ℕ) (sites : Fin n → Fin m × Fin m) (G : KTGExpr m) :
    (singularize (quantumLieTarget M LT cs Φ) n sites G).HasOrderGe n ∧
      (singularize (quantumLieTarget M LT cs Φ) n sites G).coeff n =
        (List.ofFn fun r : Fin n => M.casimirTensor (LT.rep m) (sites r).1 (sites r).2).prod *
          (quantumLieInvariant M LT cs Φ m (Quot.mk KTGRel G)).coeff 0 :=
  ⟨kontsevichIntegral_finiteType_vanishing (quantumLieTarget M LT cs Φ) n sites G,
    kontsevichIntegral_leadingSymbol (quantumLieTarget M LT cs Φ) n sites G⟩

end MetricLieTower

end PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich
