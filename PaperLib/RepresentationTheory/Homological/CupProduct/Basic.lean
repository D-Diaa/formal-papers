module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Alexander--Whitney Cochain and Cohomology Cup Products

This module constructs prefix tuple products `prefixProd`, the inhomogeneous Alexander--Whitney
cup products `cochainCup` and `cochainCupWith` on group cochains, proves their graded Leibniz
coboundary law, and descends them via cocycles (`cocyclesCup`) to the `k`-bilinear cohomology cup
products `cup` and `cupWith`.

## Main declarations

* `groupCohomology.prefixProd`: prefix product `g 0 * ⋯ * g (p - 1)` of a tuple `Fin r → M₀`.
* `groupCohomology.cochainCup`, `groupCohomology.cochainCupWith`: `k`-bilinear cochain cup products.
* `groupCohomology.d_cochainCup`, `groupCohomology.d_cochainCupWith`: graded Leibniz coboundary
  laws on inhomogeneous cochains.
* `groupCohomology.cocyclesCup`: `k`-bilinear cup product on inhomogeneous cocycles.
* `groupCohomology.cup`, `groupCohomology.cupWith`: `k`-bilinear cohomology cup products.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace groupCohomology

section PrefixProd

variable {M₀ : Type*} [Monoid M₀]

/-- Prefix product `g 0 * g 1 * ⋯ * g (p - 1)` of the first `p` entries of `g : Fin r → M₀`. -/
def prefixProd {r : ℕ} : (p : ℕ) → (Fin r → M₀) → M₀
  | 0, _ => 1
  | p + 1, g => if hp : p < r then prefixProd p g * g ⟨p, hp⟩ else prefixProd p g

/-- Definitional recursion equation for `prefixProd`. -/
theorem prefixProd_def {r : ℕ} (p : ℕ) (g : Fin r → M₀) :
    prefixProd p g = match p with
      | 0 => 1
      | p + 1 => if hp : p < r then prefixProd p g * g ⟨p, hp⟩ else prefixProd p g := by
  cases p <;> rfl

/-- The empty prefix product (`p = 0`) equals `1`. -/
@[simp, grind =]
theorem prefixProd_zero {r : ℕ} (g : Fin r → M₀) : prefixProd 0 g = 1 := by rfl

/-- Extending `prefixProd` by one entry when `p < r` multiplies on the right by `g ⟨p, hp⟩`. -/
@[simp, grind =]
theorem prefixProd_succ_of_lt {r p : ℕ} (hp : p < r) (g : Fin r → M₀) :
    prefixProd (p + 1) g = prefixProd p g * g ⟨p, hp⟩ := dite_eq_left hp

/-- Extending `prefixProd` past the tuple length (`r ≤ p`) leaves the product unchanged. -/
@[simp, grind =]
theorem prefixProd_succ_of_ge {r p : ℕ} (hp : r ≤ p) (g : Fin r → M₀) :
    prefixProd (p + 1) g = prefixProd p g := dite_eq_right (not_lt.mpr hp)

/-- Monoid homomorphisms commute with `prefixProd`. -/
@[simp]
theorem map_prefixProd {N₀ : Type*} [Monoid N₀] (φ : M₀ →* N₀) {r : ℕ} (p : ℕ) (g : Fin r → M₀) :
    φ (prefixProd p g) = prefixProd p (φ ∘ g) := by
  induction p with
  | zero => simp
  | succ p ih => by_cases hp : p < r <;> simp [hp, not_lt.mp, ih]

/-- Congruence of `prefixProd p` when two tuples agree on their first `p` entries. -/
theorem prefixProd_congr {r₁ r₂ p : ℕ} (hp₁ : p ≤ r₁) (hp₂ : p ≤ r₂) {g₁ : Fin r₁ → M₀}
    {g₂ : Fin r₂ → M₀}
    (h : ∀ (i : ℕ) (h₁ : i < r₁) (h₂ : i < r₂), i < p → g₁ ⟨i, h₁⟩ = g₂ ⟨i, h₂⟩) :
    prefixProd p g₁ = prefixProd p g₂ := by
  induction p with
  | zero => simp
  | succ p ih => rw [prefixProd_succ_of_lt hp₁, prefixProd_succ_of_lt hp₂,
      ih (Nat.le_of_lt hp₁) (Nat.le_of_lt hp₂) fun i h₁ h₂ hi ↦ h i h₁ h₂ (by omega),
      h p hp₁ hp₂ (Nat.lt_succ_self p)]

/-- Splitting off the leading factor `g 0` from `prefixProd (p + 1) g`. -/
theorem prefixProd_succ_eq_mul_tail {r p : ℕ} (hp : p ≤ r) (g : Fin (r + 1) → M₀) :
    prefixProd (p + 1) g = g 0 * prefixProd p (fun i : Fin r ↦ g i.succ) := by
  induction p with
  | zero => simp
  | succ p ih => rw [prefixProd_succ_of_lt (Nat.succ_lt_succ hp), ih (Nat.le_of_lt hp), mul_assoc,
      prefixProd_succ_of_lt hp]; rfl

private theorem prefixProd_contractNth_of_lt {r p : ℕ} (hp : p ≤ r) (j : Fin (r + 1))
    (hj : (j : ℕ) < p) (g : Fin (r + 1) → M₀) :
    prefixProd p (Fin.contractNth j (· * ·) g) = prefixProd (p + 1) g := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
    · rw [prefixProd_succ_of_lt hp, ih (Nat.le_of_lt hp) hjlt,
        prefixProd_succ_of_lt (Nat.succ_lt_succ hp)]
      exact congrArg _ (Fin.contractNth_apply_of_gt j (· * ·) g ⟨p, hp⟩ hjlt)
    · rw [prefixProd_succ_of_lt hp, prefixProd_succ_of_lt (Nat.succ_lt_succ hp),
        prefixProd_succ_of_lt (Nat.lt_succ_of_lt hp), mul_assoc]
      exact congrArg₂ (· * ·)
        (prefixProd_congr (Nat.le_of_lt hp) (Nat.le_of_lt (Nat.lt_succ_of_lt hp)) fun i hi₁ _ hi ↦
          Fin.contractNth_apply_of_lt j (· * ·) g ⟨i, hi₁⟩ (hjeq ▸ hi))
        (Fin.contractNth_apply_of_eq j (· * ·) g ⟨p, hp⟩ hjeq.symm)

private theorem prefixProd_contractNth_of_ge {r p : ℕ} (hp : p ≤ r) (j : Fin (r + 1))
    (hj : p ≤ (j : ℕ)) (g : Fin (r + 1) → M₀) :
    prefixProd p (Fin.contractNth j (· * ·) g) = prefixProd p g :=
  prefixProd_congr hp (Nat.le_succ_of_le hp) fun i hi₁ _ hi ↦
    Fin.contractNth_apply_of_lt j (· * ·) g ⟨i, hi₁⟩ (Nat.lt_of_lt_of_le hi hj)

/-- Multiplicativity of `prefixProd` across block concatenation `p + q ≤ r`. -/
theorem prefixProd_add {r p q : ℕ} (hpq : p + q ≤ r) (g : Fin r → M₀) :
    prefixProd (p + q) g =
      prefixProd p g * prefixProd q (fun i : Fin q ↦ g ⟨p + i, by have := i.isLt; omega⟩) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hlt : p + q < r := by omega
    rw [Nat.add_succ, prefixProd_succ_of_lt hlt, ih (Nat.le_of_lt hlt), mul_assoc,
      prefixProd_succ_of_lt (Nat.lt_succ_self q)]
    exact congrArg (prefixProd p g * ·) (congrArg (· * _)
      (prefixProd_congr (Nat.le_refl q) (Nat.le_succ q) fun _ _ _ _ ↦ rfl))

end PrefixProd

section CochainAndCohomologyCup

variable {k G : Type u} [CommRing k] [Group G]

/-- Inhomogeneous Alexander--Whitney cochain cup product
`C^p(G, M) →ₗ[k] C^q(G, N) →ₗ[k] C^r(G, M ⊗ N)` for `p + q = r`. -/
def cochainCup (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) :
    ((Fin p → G) → M.V) →ₗ[k] ((Fin q → G) → N.V) →ₗ[k] ((Fin r → G) → (M ⊗ N : Rep k G).V) :=
  LinearMap.mk₂ k
    (fun f h g ↦ TensorProduct.tmul k (f fun i ↦ g ⟨i, by have := i.isLt; omega⟩)
      (N.ρ (prefixProd p g) (h fun j ↦ g ⟨p + j, by have := j.isLt; omega⟩)))
    (fun _ _ _ ↦ funext fun _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [map_smul, TensorProduct.tmul_smul])

/-- Definitional expression for `cochainCup` via `LinearMap.mk₂`. -/
theorem cochainCup_def (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) :
    cochainCup M N p q r hpq = LinearMap.mk₂ k
      (fun f h g ↦ TensorProduct.tmul k (f fun i ↦ g ⟨i, by have := i.isLt; omega⟩)
        (N.ρ (prefixProd p g) (h fun j ↦ g ⟨p + j, by have := j.isLt; omega⟩)))
      (fun _ _ _ ↦ funext fun _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ _ ↦ funext fun _ ↦ by simp [TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ funext fun _ ↦ by simp [map_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ funext fun _ ↦ by simp [map_smul, TensorProduct.tmul_smul]) := by rfl

/-- Pointwise evaluation of the inhomogeneous Alexander--Whitney cochain cup product. -/
@[simp, grind =]
theorem cochainCup_apply (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (f : (Fin p → G) → M.V) (h : (Fin q → G) → N.V) (g : Fin r → G) :
    cochainCup M N p q r hpq f h g = TensorProduct.tmul k
      (f fun i ↦ g ⟨i, by have := i.isLt; omega⟩)
      (N.ρ (prefixProd p g) (h fun j ↦ g ⟨p + j, by have := j.isLt; omega⟩)) := by rfl

/-- Paired inhomogeneous cochain cup product along `μ : M ⊗ N ⟶ P` in `Rep k G`. -/
def cochainCupWith {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r) :
    ((Fin p → G) → M.V) →ₗ[k] ((Fin q → G) → N.V) →ₗ[k] ((Fin r → G) → P.V) :=
  (cochainCup M N p q r hpq).compr₂ (μ.hom.toLinearMap.compLeft (Fin r → G))

/-- Definitional expression for `cochainCupWith` via `cochainCup` and `μ`. -/
theorem cochainCupWith_def {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r) :
    cochainCupWith μ p q r hpq =
      (cochainCup M N p q r hpq).compr₂ (μ.hom.toLinearMap.compLeft (Fin r → G)) := by rfl

/-- Pointwise evaluation of `cochainCupWith μ` as `μ.hom` applied to `cochainCup`. -/
@[simp, grind =]
theorem cochainCupWith_apply {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r)
    (f : (Fin p → G) → M.V) (h : (Fin q → G) → N.V) (g : Fin r → G) :
    cochainCupWith μ p q r hpq f h g = μ.hom (cochainCup M N p q r hpq f h g) := by
  rw [cochainCupWith_def]; rfl

/-- Graded Leibniz coboundary formula: `d^r (f ⌣ h) = (d^p f) ⌣ h + (-1)^p • (f ⌣ d^q h)`. -/
theorem d_cochainCup (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (f : (Fin p → G) → M.V) (h : (Fin q → G) → N.V) :
    inhomogeneousCochains.d (M ⊗ N) r (cochainCup M N p q r hpq f h) =
      cochainCup M N (p + 1) q (r + 1) (by omega) (inhomogeneousCochains.d M p f) h +
        (-1 : k) ^ p •
          cochainCup M N p (q + 1) (r + 1) (by omega) f (inhomogeneousCochains.d N q h) := by
  subst hpq; funext g
  simp only [inhomogeneousCochains.d_hom_apply, Pi.add_apply, Pi.smul_apply, cochainCup_apply]
  let gL : Fin (p + 1) → G := fun m ↦ g ⟨m, by have := m.isLt; omega⟩
  let gR : Fin (q + 1) → G := fun m ↦ g ⟨p + m, by have := m.isLt; omega⟩
  let hT : Fin q → G := fun j ↦ g ⟨p + 1 + j, by have := j.isLt; omega⟩
  have h0 : (M ⊗ N : Rep k G).ρ (g 0) (TensorProduct.tmul k
        (f fun i : Fin p ↦ g (⟨i.val, by have := i.isLt; omega⟩ : Fin (p + q)).succ)
        (N.ρ (prefixProd p fun i : Fin (p + q) ↦ g i.succ)
          (h fun j : Fin q ↦ g (⟨p + j.val, by have := j.isLt; omega⟩ : Fin (p + q)).succ))) =
      TensorProduct.tmul k (M.ρ (gL 0) (f fun i : Fin p ↦ gL i.succ))
        (N.ρ (prefixProd (p + 1) g) (h hT)) := by
    change (M.ρ.tprod N.ρ) (g 0) _ = _; rw [Representation.tprod_apply, TensorProduct.map_tmul,
      prefixProd_succ_eq_mul_tail (Nat.le_add_right p q) g, map_mul, mul_apply_eq_comp]
    exact congrArg₂ (TensorProduct.tmul k) rfl (congrArg (N.ρ (g 0)) (congrArg (N.ρ _)
      (congrArg h (funext fun j ↦ congrArg g (Fin.ext (by dsimp; omega))))))
  let term : Fin (p + (q + 1)) → (M ⊗ N : Rep k G).V := fun j ↦ (-1 : k) ^ ((j : ℕ) + 1) •
    cochainCup M N p q (p + q) rfl f h
      (Fin.contractNth (j.cast (Nat.add_assoc p q 1).symm) (· * ·) g)
  have hsum : (∑ j : Fin (p + q + 1), (-1 : k) ^ ((j : ℕ) + 1) •
        cochainCup M N p q (p + q) rfl f h (Fin.contractNth j (· * ·) g)) =
      (∑ x : Fin p, (-1 : k) ^ ((x.castSucc : ℕ) + 1) • TensorProduct.tmul k
        (f (Fin.contractNth x.castSucc (· * ·) gL)) (N.ρ (prefixProd (p + 1) g) (h hT))) +
      (∑ x : Fin (q + 1), ((-1 : k) ^ p * (-1 : k) ^ ((x : ℕ) + 1)) • TensorProduct.tmul k
        (f fun i ↦ g ⟨i, by have := i.isLt; omega⟩)
        (N.ρ (prefixProd p g) (h (Fin.contractNth x (· * ·) gR)))) := by
    have heq : (∑ j : Fin (p + q + 1), (-1 : k) ^ ((j : ℕ) + 1) •
          cochainCup M N p q (p + q) rfl f h (Fin.contractNth j (· * ·) g)) =
        ∑ j : Fin (p + (q + 1)), term j := (Fin.sum_congr' _ (Nat.add_assoc p q 1).symm).symm
    rw [heq, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · dsimp only [term, cochainCup_apply, Fin.val_castAdd, Fin.val_castSucc]
      refine congrArg (_ • ·) (congrArg₂ (TensorProduct.tmul k) (congrArg f (funext fun i ↦ ?_)) ?_)
      · rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
        · rw [Fin.contractNth_apply_of_lt _ _ g _ (by simp [hlt]),
            Fin.contractNth_apply_of_lt _ _ gL i (by simp [hlt])]; rfl
        · rw [Fin.contractNth_apply_of_eq _ _ g _ (by simp [heq]),
            Fin.contractNth_apply_of_eq _ _ gL i (by simp [heq])]; rfl
        · rw [Fin.contractNth_apply_of_gt _ _ g _ (by simp [hgt]),
            Fin.contractNth_apply_of_gt _ _ gL i (by simp [hgt])]; rfl
      · rw [prefixProd_contractNth_of_lt (Nat.le_add_right p q) _ (by simp [j.isLt])]
        refine congrArg (N.ρ _) (congrArg h (funext fun l ↦ ?_))
        rw [Fin.contractNth_apply_of_gt _ _ g ⟨p + l, by have := l.isLt; omega⟩
          (by simp; have := j.isLt; omega)]
        exact congrArg g (Fin.ext (by dsimp; omega))
    · dsimp only [term, cochainCup_apply, Fin.val_natAdd]; rw [← pow_add, add_assoc]
      refine congrArg (_ • ·) (congrArg₂ (TensorProduct.tmul k) (congrArg f (funext fun i ↦
        Fin.contractNth_apply_of_lt _ _ g ⟨i, by have := i.isLt; omega⟩
          (by simp; have := i.isLt; omega))) ?_)
      rw [prefixProd_contractNth_of_ge (Nat.le_add_right p q) _ (by simp)]
      refine congrArg (N.ρ _) (congrArg h (funext fun l ↦ ?_))
      rcases lt_trichotomy (l : ℕ) (j : ℕ) with hlt | heq | hgt
      · rw [Fin.contractNth_apply_of_lt _ _ g _ (by simp; omega),
          Fin.contractNth_apply_of_lt j _ gR l hlt]; rfl
      · rw [Fin.contractNth_apply_of_eq _ _ g _ (by simp [heq]),
          Fin.contractNth_apply_of_eq j _ gR l heq]
        exact congrArg₂ (· * ·) rfl (congrArg g (Fin.ext (by dsimp; omega)))
      · rw [Fin.contractNth_apply_of_gt _ _ g _ (by simp; omega),
          Fin.contractNth_apply_of_gt j _ gR l hgt]
        exact congrArg g (Fin.ext (by dsimp; omega))
  have hsum' : (∑ j : Fin (p + q + 1), (-1 : k) ^ ((j : ℕ) + 1) • TensorProduct.tmul k
        (f fun i ↦ Fin.contractNth j (· * ·) g ⟨i, by have := i.isLt; omega⟩)
        (N.ρ (prefixProd p (Fin.contractNth j (· * ·) g))
          (h fun l ↦ Fin.contractNth j (· * ·) g ⟨p + l, by have := l.isLt; omega⟩))) = _ := hsum
  rw [h0, hsum', TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, smul_add,
    Fin.sum_univ_castSucc (n := p), TensorProduct.add_tmul, TensorProduct.sum_tmul,
    map_sum, TensorProduct.tmul_sum, Finset.smul_sum]
  simp only [map_smul, TensorProduct.tmul_smul, mul_smul, ← TensorProduct.smul_tmul']
  have hcancel : (-1 : k) ^ ((Fin.last p : ℕ) + 1) • TensorProduct.tmul k
        (f (Fin.contractNth (Fin.last p) (· * ·) gL)) (N.ρ (prefixProd (p + 1) g) (h hT)) +
      (-1 : k) ^ p • TensorProduct.tmul k (f fun i ↦ g ⟨i, by have := i.isLt; omega⟩)
        (N.ρ (prefixProd p g) (N.ρ (gR 0) (h fun i : Fin q ↦ gR i.succ))) = 0 := by
    have hlast : Fin.contractNth (Fin.last p) (· * ·) gL =
        fun i : Fin p ↦ g ⟨i, by have := i.isLt; omega⟩ :=
      funext fun i ↦ Fin.contractNth_apply_of_lt _ _ gL i i.isLt
    have hact : N.ρ (prefixProd p g) (N.ρ (gR 0) (h fun i : Fin q ↦ gR i.succ)) =
        N.ρ (prefixProd (p + 1) g) (h hT) := by
      rw [prefixProd_succ_of_lt (by omega : p < p + q + 1), map_mul, mul_apply_eq_comp]
      exact congrArg (N.ρ (prefixProd p g)) (congrArg₂ (fun x y ↦ N.ρ x (h y)) rfl
        (funext fun j ↦ congrArg g (Fin.ext (by dsimp [gR, hT]; omega))))
    rw [Fin.val_last, hlast, hact, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  exact calc
    _ = TensorProduct.tmul k (M.ρ (gL 0) (f fun i ↦ gL i.succ)) (N.ρ (prefixProd (p + 1) g)
          (h hT)) + (∑ x : Fin p, (-1 : k) ^ ((x.castSucc : ℕ) + 1) • TensorProduct.tmul k
            (f (Fin.contractNth x.castSucc (· * ·) gL)) (N.ρ (prefixProd (p + 1) g) (h hT))) +
        0 + (∑ x : Fin (q + 1), (-1 : k) ^ p • (-1 : k) ^ ((x : ℕ) + 1) • TensorProduct.tmul k
          (f fun i ↦ g ⟨i, by have := i.isLt; omega⟩)
          (N.ρ (prefixProd p g) (h (Fin.contractNth x (· * ·) gR)))) := by abel
    _ = _ := by rw [← hcancel]; abel

/-- Graded Leibniz coboundary formula for `cochainCupWith μ`. -/
theorem d_cochainCupWith {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r)
    (f : (Fin p → G) → M.V) (h : (Fin q → G) → N.V) :
    inhomogeneousCochains.d P r (cochainCupWith μ p q r hpq f h) =
      cochainCupWith μ (p + 1) q (r + 1) (by omega) (inhomogeneousCochains.d M p f) h +
        (-1 : k) ^ p •
          cochainCupWith μ p (q + 1) (r + 1) (by omega) f (inhomogeneousCochains.d N q h) := by
  have hcomm := HomologicalComplex.Hom.comm_apply
    (cochainsMap (A := M ⊗ N) (MonoidHom.id G) μ) r (r + 1) (cochainCup M N p q r hpq f h)
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at hcomm
  change inhomogeneousCochains.d P r (cochainCupWith μ p q r hpq f h) =
    ((cochainsMap (A := M ⊗ N) (MonoidHom.id G) μ).f (r + 1)).hom _ at hcomm
  rw [hcomm, d_cochainCup, map_add, map_smul]; rfl

/-- Cocycle closure: the inhomogeneous cup product of two cocycles is a cocycle. -/
theorem d_cochainCup_eq_zero {M N : Rep k G} {p q r : ℕ} (hpq : p + q = r)
    {f : (Fin p → G) → M.V} {h : (Fin q → G) → N.V}
    (hf : inhomogeneousCochains.d M p f = 0) (hh : inhomogeneousCochains.d N q h = 0) :
    inhomogeneousCochains.d (M ⊗ N) r (cochainCup M N p q r hpq f h) = 0 := by
  rw [d_cochainCup, hf, hh, LinearMap.map_zero₂, map_zero, smul_zero, add_zero]

/-- Left coboundary identity: `(d u) ⌣ h = d (u ⌣ h)` whenever `d h = 0`. -/
theorem cochainCup_d_left {M N : Rep k G} {p q r : ℕ} (hpq : p + q = r)
    (u : (Fin p → G) → M.V) {h : (Fin q → G) → N.V} (hh : inhomogeneousCochains.d N q h = 0) :
    cochainCup M N (p + 1) q (r + 1) (by omega) (inhomogeneousCochains.d M p u) h =
      inhomogeneousCochains.d (M ⊗ N) r (cochainCup M N p q r hpq u h) := by
  rw [d_cochainCup, hh, map_zero, smul_zero, add_zero]

/-- Right coboundary identity: `f ⌣ (d v) = d ((-1)^p • (f ⌣ v))` whenever `d f = 0`. -/
theorem cochainCup_d_right {M N : Rep k G} {p q r : ℕ} (hpq : p + q = r)
    {f : (Fin p → G) → M.V} (hf : inhomogeneousCochains.d M p f = 0) (v : (Fin q → G) → N.V) :
    cochainCup M N p (q + 1) (r + 1) (by omega) f (inhomogeneousCochains.d N q v) =
      inhomogeneousCochains.d (M ⊗ N) r ((-1 : k) ^ p • cochainCup M N p q r hpq f v) := by
  rw [map_smul, d_cochainCup, hf, LinearMap.map_zero₂, zero_add, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]

private theorem d_iCocycles (A : Rep k G) (n : ℕ) (a : cocycles A n) :
    inhomogeneousCochains.d A n (iCocycles A n a) = 0 := by
  rw [← inhomogeneousCochains.d_def]
  exact (inhomogeneousCochains A).moduleCat_d_iCycles_apply n (n + 1) a

private def cocyclesCupLeft (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) (a : cocycles M p) :
    cocycles N q ⟶ cocycles (M ⊗ N) r :=
  (inhomogeneousCochains (M ⊗ N)).liftCycles
    (iCocycles N q ≫ ModuleCat.ofHom (Y := (inhomogeneousCochains (M ⊗ N)).X r)
      (cochainCup M N p q r hpq (iCocycles M p a))) (r + 1) (by simp)
    (ModuleCat.hom_ext <| LinearMap.ext fun b ↦ by
      change (inhomogeneousCochains (M ⊗ N)).d r (r + 1) _ = 0; rw [inhomogeneousCochains.d_def]
      exact d_cochainCup_eq_zero hpq (d_iCocycles M p a) (d_iCocycles N q b))

private theorem iCocycles_cocyclesCupLeft (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (a : cocycles M p) (b : cocycles N q) :
    iCocycles (M ⊗ N) r (cocyclesCupLeft M N p q r hpq a b) =
      cochainCup M N p q r hpq (iCocycles M p a) (iCocycles N q b) :=
  ConcreteCategory.congr_hom ((inhomogeneousCochains (M ⊗ N)).liftCycles_i _ _ _ _) b

/-- The `k`-bilinear cup product `Z^p(G, M) →ₗ[k] Z^q(G, N) →ₗ[k] Z^r(G, M ⊗ N)` on cocycles. -/
def cocyclesCup (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) :
    (cocycles M p : Type u) →ₗ[k] (cocycles N q : Type u) →ₗ[k] (cocycles (M ⊗ N) r : Type u) where
  toFun a := (cocyclesCupLeft M N p q r hpq a).hom
  map_add' a₁ a₂ := LinearMap.ext fun b ↦
    (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_injective r <| by
      rw [LinearMap.add_apply, map_add]
      change iCocycles (M ⊗ N) r _ = iCocycles (M ⊗ N) r _ + iCocycles (M ⊗ N) r _
      rw [iCocycles_cocyclesCupLeft, iCocycles_cocyclesCupLeft, iCocycles_cocyclesCupLeft,
        map_add, LinearMap.map_add₂]
  map_smul' c a := LinearMap.ext fun b ↦
    (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_injective r <| by
      rw [RingHom.id_apply, LinearMap.smul_apply, map_smul]
      change iCocycles (M ⊗ N) r _ = c • iCocycles (M ⊗ N) r _
      rw [iCocycles_cocyclesCupLeft, iCocycles_cocyclesCupLeft, map_smul, LinearMap.map_smul₂]

/-- Cochain representative of `cocyclesCup` under `iCocycles`. -/
@[simp]
theorem iCocycles_cocyclesCup (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (a : cocycles M p) (b : cocycles N q) :
    (dsimp% (iCocycles (M ⊗ N) r (cocyclesCup M N p q r hpq a b))) =
      cochainCup M N p q r hpq (iCocycles M p a) (iCocycles N q b) :=
  iCocycles_cocyclesCupLeft M N p q r hpq a b

private theorem π_toCocycles_apply (A : Rep k G) (m : ℕ) (x : (inhomogeneousCochains A).X m) :
    π A (m + 1) (toCocycles A m (m + 1) x) = 0 := by
  rw [← ModuleCat.comp_apply]
  change ((inhomogeneousCochains A).toCycles m (m + 1) ≫
    (inhomogeneousCochains A).homologyπ (m + 1)) x = 0
  rw [(inhomogeneousCochains A).toCycles_comp_homologyπ]; rfl

private theorem π_cocyclesCup_toCycles_right (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (a : cocycles M p) (i : ℕ) (v : (inhomogeneousCochains N).X i) :
    π (M ⊗ N) r (cocyclesCup M N p q r hpq a (toCocycles N i q v)) = 0 := by
  by_cases hiq : (ComplexShape.up ℕ).Rel i q
  · obtain rfl : i + 1 = q := hiq; obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨p + i, by omega⟩
    suffices cocyclesCup M N p (i + 1) (m + 1) hpq a (toCocycles N i (i + 1) v) =
        toCocycles (M ⊗ N) m (m + 1)
          ((-1 : k) ^ p • cochainCup M N p i m (by omega) (iCocycles M p a) v) by
      rw [this, π_toCocycles_apply]
    apply (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_injective (m + 1)
    change iCocycles (M ⊗ N) (m + 1) _ = iCocycles (M ⊗ N) (m + 1) _
    rw [iCocycles_cocyclesCup, (inhomogeneousCochains N).moduleCat_iCycles_toCycles_apply (i + 1) i,
      (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_toCycles_apply (m + 1) m,
      inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    exact cochainCup_d_right (by omega) (d_iCocycles M p a) v
  · have hz : toCocycles N i q = 0 := (inhomogeneousCochains N).toCycles_eq_zero hiq
    rw [hz]; simp

private theorem π_cocyclesCup_toCycles_left (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (i : ℕ) (u : (inhomogeneousCochains M).X i) (b : cocycles N q) :
    π (M ⊗ N) r (cocyclesCup M N p q r hpq (toCocycles M i p u) b) = 0 := by
  by_cases hip : (ComplexShape.up ℕ).Rel i p
  · obtain rfl : i + 1 = p := hip; obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨i + q, by omega⟩
    suffices cocyclesCup M N (i + 1) q (m + 1) hpq (toCocycles M i (i + 1) u) b =
        toCocycles (M ⊗ N) m (m + 1) (cochainCup M N i q m (by omega) u (iCocycles N q b)) by
      rw [this, π_toCocycles_apply]
    apply (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_injective (m + 1)
    change iCocycles (M ⊗ N) (m + 1) _ = iCocycles (M ⊗ N) (m + 1) _
    rw [iCocycles_cocyclesCup, (inhomogeneousCochains M).moduleCat_iCycles_toCycles_apply (i + 1) i,
      (inhomogeneousCochains (M ⊗ N)).moduleCat_iCycles_toCycles_apply (m + 1) m,
      inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    exact cochainCup_d_left (by omega) u (d_iCocycles N q b)
  · have hz : toCocycles M i p = 0 := (inhomogeneousCochains M).toCycles_eq_zero hip
    rw [hz]; simp

private def cupHomologyLeft (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) (a : cocycles M p) :
    groupCohomology N q ⟶ groupCohomology (M ⊗ N) r :=
  (CokernelCofork.IsColimit.desc' ((inhomogeneousCochains N).homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (cocyclesCup M N p q r hpq a) ≫ π (M ⊗ N) r)
    (by ext v; exact π_cocyclesCup_toCycles_right M N p q r hpq a _ v)).1

private theorem cupHomologyLeft_π (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (a : cocycles M p) (b : cocycles N q) :
    (cupHomologyLeft M N p q r hpq a).hom (π N q b) =
      π (M ⊗ N) r (cocyclesCup M N p q r hpq a b) :=
  ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    ((inhomogeneousCochains N).homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (cocyclesCup M N p q r hpq a) ≫ π (M ⊗ N) r) _).2 b

private def cupCyclesHomology (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) :
    cocycles M p ⟶ ModuleCat.of k
      ((groupCohomology N q : Type u) →ₗ[k] (groupCohomology (M ⊗ N) r : Type u)) :=
  ModuleCat.ofHom (X := cocycles M p)
    { toFun a := (cupHomologyLeft M N p q r hpq a).hom
      map_add' a₁ a₂ := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := (inhomogeneousCochains N).moduleCat_homologyπ_surjective q β
        change (cupHomologyLeft M N p q r hpq (a₁ + a₂)).hom (π N q b) =
          (cupHomologyLeft M N p q r hpq a₁).hom (π N q b) +
            (cupHomologyLeft M N p q r hpq a₂).hom (π N q b)
        rw [cupHomologyLeft_π, cupHomologyLeft_π, cupHomologyLeft_π, LinearMap.map_add₂, map_add]
      map_smul' c a := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := (inhomogeneousCochains N).moduleCat_homologyπ_surjective q β
        change (cupHomologyLeft M N p q r hpq (c • a)).hom (π N q b) =
          c • (cupHomologyLeft M N p q r hpq a).hom (π N q b)
        rw [cupHomologyLeft_π, cupHomologyLeft_π, LinearMap.map_smul₂, map_smul] }

private theorem toCycles_comp_cupCyclesHomology (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) :
    toCocycles M ((ComplexShape.up ℕ).prev p) p ≫ cupCyclesHomology M N p q r hpq = 0 := by
  ext u : 2; refine LinearMap.ext fun β ↦ ?_
  obtain ⟨b, rfl⟩ := (inhomogeneousCochains N).moduleCat_homologyπ_surjective q β
  exact (cupHomologyLeft_π M N p q r hpq _ b).trans
    (π_cocyclesCup_toCycles_left M N p q r hpq _ u b)

/-- The `k`-bilinear cohomology cup product
`H^p(G, M) →ₗ[k] H^q(G, N) →ₗ[k] H^r(G, M ⊗ N)` for `p + q = r`. -/
def cup (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r) :
    (groupCohomology M p : Type u) →ₗ[k] (groupCohomology N q : Type u) →ₗ[k]
      (groupCohomology (M ⊗ N) r : Type u) :=
  (CokernelCofork.IsColimit.desc' ((inhomogeneousCochains M).homologyIsCokernel _ p rfl)
    (cupCyclesHomology M N p q r hpq) (toCycles_comp_cupCyclesHomology M N p q r hpq)).1.hom

/-- Evaluation of the cohomology cup product `cup` on cocycle classes `π M p a` and `π N q b`. -/
@[simp, grind =]
theorem cup_π_π (M N : Rep k G) (p q r : ℕ) (hpq : p + q = r)
    (a : cocycles M p) (b : cocycles N q) :
    cup M N p q r hpq (π M p a) (π N q b) = π (M ⊗ N) r (cocyclesCup M N p q r hpq a b) := by
  have hfac := ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    ((inhomogeneousCochains M).homologyIsCokernel _ p rfl)
    (cupCyclesHomology M N p q r hpq) (toCycles_comp_cupCyclesHomology M N p q r hpq)).2 a
  rw [cup, ← cupHomologyLeft_π]; exact LinearMap.congr_fun hfac _

/-- Paired cohomology cup product along `μ : M ⊗ N ⟶ P` in `Rep k G`. -/
def cupWith {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r) :
    (groupCohomology M p : Type u) →ₗ[k] (groupCohomology N q : Type u) →ₗ[k]
      (groupCohomology P r : Type u) :=
  (cup M N p q r hpq).compr₂ (map (A := M ⊗ N) (MonoidHom.id G) μ r).hom

/-- Definitional expression for `cupWith` via `cup` and the induced map on cohomology. -/
theorem cupWith_def {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r) :
    cupWith μ p q r hpq =
      (cup M N p q r hpq).compr₂ (map (A := M ⊗ N) (MonoidHom.id G) μ r).hom := by rfl

/-- Evaluation of `cupWith μ` as the induced map of `μ` applied to `cup`. -/
@[simp, grind =]
theorem cupWith_eq_map_cup {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r)
    (α : groupCohomology M p) (β : groupCohomology N q) :
    cupWith μ p q r hpq α β = map (A := M ⊗ N) (MonoidHom.id G) μ r (cup M N p q r hpq α β) := by
  rw [cupWith_def]; rfl

/-- Evaluation of `cupWith μ` on cocycle classes `π M p a` and `π N q b`. -/
theorem cupWith_π_π {M N P : Rep k G} (μ : M ⊗ N ⟶ P) (p q r : ℕ) (hpq : p + q = r)
    (a : cocycles M p) (b : cocycles N q) :
    cupWith μ p q r hpq (π M p a) (π N q b) =
      π P r (cocyclesMk (cochainCupWith μ p q r hpq (iCocycles M p a) (iCocycles N q b)) (by
        rw [d_cochainCupWith, d_iCocycles, d_iCocycles, LinearMap.map_zero₂, map_zero,
          smul_zero, add_zero])) := by
  rw [cupWith_eq_map_cup, cup_π_π, π_map_apply]; congr 1
  apply (inhomogeneousCochains P).moduleCat_iCycles_injective r
  refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply (inhomogeneousCochains (M ⊗ N)) r
    (cochainsMap (A := M ⊗ N) (MonoidHom.id G) μ) (cocyclesCup M N p q r hpq a b)).trans ?_
  rw [iCocycles_mk]
  change ((cochainsMap (A := M ⊗ N) (MonoidHom.id G) μ).f r).hom (iCocycles (M ⊗ N) r _) = _
  rw [iCocycles_cocyclesCup]; rfl

end CochainAndCohomologyCup

end groupCohomology
