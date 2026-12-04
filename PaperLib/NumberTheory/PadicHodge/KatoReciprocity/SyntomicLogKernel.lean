module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pro-$p$ Modular Diamond Towers and Filtered Crystalline Frobenius Modules

Under standard Lean axioms, this module develops the foundational arithmetic and linear-algebraic
infrastructure for Tsuji–Kato syntomic comparison on pro-$p$ modular towers $X_1(N p^n)$ ($n \ge 1$)
over an arbitrary characteristic-zero field $E$:

1. **Pro-$p$ diamond unit groups and wild fiber Galois trace**: reduction homomorphisms on
   $(\mathbb{Z}/N p^n \mathbb{Z})^\times$, explicit $p$-fold wild lifts for $n \ge 1$, exact fiber
   cardinality $p$ (`card_diamondStepFiber_eq`), sharpness at $n = 0$ (`tame_base_fiber_card_ne_p`),
   and $(\mathbb{Z}/N p^n \mathbb{Z})^\times$-equivariant tower trace (`traceTower_diamondTower`,
   `traceTower_pullbackTower`).
2. **Filtered crystalline Frobenius modules and Euler operators**: `FilteredFrobeniusModule`,
   stationarity of $\mathrm{Fil}^r D = \mathrm{Fil}^1 D$ across $1 \le r \le k - 1$, crystalline
   Euler operators $1 - p^{-r}\varphi$ (`synConeOp`) and $1 - p^{r-1}\varphi^{-1}$ (`crisEulerOp`),
   Poincaré-duality adjointness (`deRham_pairing_crisEulerOp_eq_synConeOp_dual`), explicit
   quadratic Eichler–Shimura resolvent (`isSyntomicInvertible_of_quad_hecke`), morphisms
   `FilteredFrobeniusHom`, concrete ordinary ($p = 5, k = 2$) and supersingular ($p = 3, k = 4,
   a_3 = 0$) realizations, and the exceptional-eigenvalue $\alpha_p = p^r$ sharpness obstruction.
-/

@[expose] public section

namespace NumberTheory.SyntomicLogKernel

/-! ### 1. Pro-$p$ diamond unit groups and cyclotomic tower trace -/

/-- The diamond operator unit group $(\mathbb{Z}/N p^n \mathbb{Z})^\times$ at tame level $N$,
prime base $p$, and pro-$p$ tower level $n$. -/
abbrev DiamondUnits (N p n : ℕ) : Type :=
  (ZMod (N * p ^ n))ˣ

/-- Canonical reduction homomorphism $(\mathbb{Z}/N p^m \mathbb{Z})^\times \to
(\mathbb{Z}/N p^n \mathbb{Z})^\times$ for $n \le m$. -/
def diamondCastHom (N p : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    DiamondUnits N p m →* DiamondUnits N p n :=
  Units.map
    (ZMod.castHom (Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow p hnm)) (ZMod (N * p ^ n))).toMonoidHom

/-- Single-step level reduction $(\mathbb{Z}/N p^{n+1} \mathbb{Z})^\times \to
(\mathbb{Z}/N p^n \mathbb{Z})^\times$. -/
def diamondStepHom (N p n : ℕ) :
    DiamondUnits N p (n + 1) →* DiamondUnits N p n :=
  diamondCastHom N p (Nat.le_succ n)

@[scoped simp]
lemma diamondCastHom_refl (N p n : ℕ) (u : DiamondUnits N p n) :
    diamondCastHom N p (le_rfl : n ≤ n) u = u := by
  apply Units.ext
  simp [diamondCastHom]

lemma diamondCastHom_trans (N p : ℕ) {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (u : DiamondUnits N p l) :
    diamondCastHom N p hnm (diamondCastHom N p hml u) =
      diamondCastHom N p (le_trans hnm hml) u := by
  apply Units.ext
  have h_comp := ZMod.castHom_comp
    (Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow p hnm))
    (Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow p hml))
  exact DFunLike.congr_fun h_comp (u : ZMod (N * p ^ l))

@[scoped simp]
lemma diamondStepHom_val_natCast (N p n a : ℕ) (ha : a.Coprime (N * p ^ (n + 1))) :
    ((diamondStepHom N p n (ZMod.unitOfCoprime a ha) : DiamondUnits N p n) :
      ZMod (N * p ^ n)) = (a : ZMod (N * p ^ n)) := by
  simp [diamondStepHom, diamondCastHom, ZMod.coe_unitOfCoprime]

/-- For $n \ge 1$, shifting a representative coprime to $N p^n$ by $j \cdot N p^n$ preserves
coprimality to $N p^{n+1}$. -/
lemma coprime_shift_succ_of_one_le {N p n a j : ℕ} (hn : 1 ≤ n)
    (ha : a.Coprime (N * p ^ n)) :
    (a + j * (N * p ^ n)).Coprime (N * p ^ (n + 1)) := by
  have h_mod : (a + j * (N * p ^ n)).Coprime (N * p ^ n) := by
    rw [Nat.coprime_add_mul_right_left]
    exact ha
  have h_N : (a + j * (N * p ^ n)).Coprime N :=
    h_mod.coprime_dvd_right (Nat.dvd_mul_right N (p ^ n))
  have h_p_dvd : p ∣ N * p ^ n :=
    dvd_trans (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hn)) (Nat.dvd_mul_left (p ^ n) N)
  have h_p : (a + j * (N * p ^ n)).Coprime p := h_mod.coprime_dvd_right h_p_dvd
  exact h_N.mul_right (h_p.pow_right (n + 1))

/-- Explicit $j$-th wild fiber lift ($j \in \mathrm{Fin}\, p$) of a diamond unit
$v \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$ into $(\mathbb{Z}/N p^{n+1} \mathbb{Z})^\times$
for $n \ge 1$. -/
def diamondStepLift {N p n : ℕ} (hn : 1 ≤ n) (v : DiamondUnits N p n) (j : Fin p) :
    DiamondUnits N p (n + 1) :=
  ZMod.unitOfCoprime ((v : ZMod (N * p ^ n)).val + j.val * (N * p ^ n))
    (coprime_shift_succ_of_one_le hn (ZMod.val_coe_unit_coprime v))

@[scoped simp]
lemma diamondStepHom_diamondStepLift {N p n : ℕ} [NeZero N] [NeZero p]
    (hn : 1 ≤ n) (v : DiamondUnits N p n) (j : Fin p) :
    diamondStepHom N p n (diamondStepLift hn v j) = v := by
  apply Units.ext
  rw [diamondStepLift, diamondStepHom_val_natCast]
  have h_zero : ((N * p ^ n : ℕ) : ZMod (N * p ^ n)) = 0 := ZMod.natCast_self (N * p ^ n)
  rw [Nat.cast_add, Nat.cast_mul, h_zero, mul_zero, add_zero, ZMod.natCast_zmod_val]

lemma diamondStepLift_injective {N p n : ℕ} [NeZero N] [NeZero p]
    (hn : 1 ≤ n) (v : DiamondUnits N p n) :
    Function.Injective (diamondStepLift hn v) := by
  intro j₁ j₂ h_eq
  have h_mod_pos : 0 < N * p ^ n := Nat.mul_pos (NeZero.pos N) (pow_pos (NeZero.pos p) n)
  have h_v_lt : (v : ZMod (N * p ^ n)).val < N * p ^ n := ZMod.val_lt (v : ZMod (N * p ^ n))
  have h_coe :
      ((diamondStepLift hn v j₁ : DiamondUnits N p (n + 1)) : ZMod (N * p ^ (n + 1))) =
        ((diamondStepLift hn v j₂ : DiamondUnits N p (n + 1)) : ZMod (N * p ^ (n + 1))) :=
    congrArg Units.val h_eq
  simp only [diamondStepLift, ZMod.coe_unitOfCoprime] at h_coe
  have h_val := congrArg ZMod.val h_coe
  rw [ZMod.val_natCast, ZMod.val_natCast] at h_val
  have h_bound : ∀ j : Fin p, (v : ZMod (N * p ^ n)).val + j.val * (N * p ^ n) <
      N * p ^ (n + 1) := fun j ↦ by
    calc (v : ZMod (N * p ^ n)).val + j.val * (N * p ^ n)
        < N * p ^ n + j.val * (N * p ^ n) := Nat.add_lt_add_right h_v_lt _
      _ = (j.val + 1) * (N * p ^ n) := by ring
      _ ≤ p * (N * p ^ n) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
      _ = N * p ^ (n + 1) := by ring
  rw [Nat.mod_eq_of_lt (h_bound j₁), Nat.mod_eq_of_lt (h_bound j₂)] at h_val
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right h_mod_pos (Nat.add_left_cancel h_val))

/-- The finite fiber of `diamondStepHom N p n` over $v \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$. -/
def diamondStepFiber (N p n : ℕ) [NeZero N] [NeZero p] (v : DiamondUnits N p n) :
    Finset (DiamondUnits N p (n + 1)) :=
  Finset.univ.filter (fun u ↦ diamondStepHom N p n u = v)

lemma mem_diamondStepFiber_iff (N p n : ℕ) [NeZero N] [NeZero p]
    (v : DiamondUnits N p n) (u : DiamondUnits N p (n + 1)) :
    u ∈ diamondStepFiber N p n v ↔ diamondStepHom N p n u = v :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))

/-- For every wild tower level $n \ge 1$, the reduction fiber of
$(\mathbb{Z}/N p^{n+1} \mathbb{Z})^\times \to (\mathbb{Z}/N p^n \mathbb{Z})^\times$ over every
$v \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$ has cardinality exactly $p$. -/
theorem card_diamondStepFiber_eq (N p n : ℕ) [NeZero N] [NeZero p]
    (hn : 1 ≤ n) (v : DiamondUnits N p n) :
    (diamondStepFiber N p n v).card = p := by
  have h_eq : diamondStepFiber N p n v = Finset.univ.image (diamondStepLift hn v) := by
    ext u
    rw [mem_diamondStepFiber_iff, Finset.mem_image]
    constructor
    · intro hu
      let m := (u : ZMod (N * p ^ (n + 1))).val
      have hm_lt : m < (N * p ^ n) * p := by
        have h1 : m < N * p ^ (n + 1) := ZMod.val_lt (u : ZMod (N * p ^ (n + 1)))
        have h2 : N * p ^ (n + 1) = (N * p ^ n) * p := by ring
        omega
      let q := m / (N * p ^ n)
      refine ⟨⟨q, Nat.div_lt_of_lt_mul hm_lt⟩, Finset.mem_univ _, ?_⟩
      have hu_cast : ((diamondStepHom N p n u : DiamondUnits N p n) : ZMod (N * p ^ n)) =
          (v : ZMod (N * p ^ n)) := congrArg Units.val hu
      have hm_cast : (m : ZMod (N * p ^ n)) = (v : ZMod (N * p ^ n)) := by
        have h_u_nat : ((m : ℕ) : ZMod (N * p ^ (n + 1))) = (u : ZMod (N * p ^ (n + 1))) :=
          ZMod.natCast_zmod_val (u : ZMod (N * p ^ (n + 1)))
        have h_hom :
            ZMod.castHom (Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow p (Nat.le_succ n)))
              (ZMod (N * p ^ n)) (u : ZMod (N * p ^ (n + 1))) = (v : ZMod (N * p ^ n)) := hu_cast
        rw [← h_u_nat, map_natCast] at h_hom
        exact h_hom
      have hm_decomp : (v : ZMod (N * p ^ n)).val + q * (N * p ^ n) = m := by
        have hm_mod : m % (N * p ^ n) = (v : ZMod (N * p ^ n)).val := by
          rw [← ZMod.val_natCast (N * p ^ n) m, hm_cast]
        have h_div := Nat.div_add_mod m (N * p ^ n)
        rw [hm_mod, mul_comm (N * p ^ n) q] at h_div
        linarith
      apply Units.ext
      rw [diamondStepLift, ZMod.coe_unitOfCoprime, hm_decomp]
      exact ZMod.natCast_zmod_val (u : ZMod (N * p ^ (n + 1)))
    · rintro ⟨j, _, rfl⟩
      exact diamondStepHom_diamondStepLift hn v j
  rw [h_eq, Finset.card_image_of_injective _ (diamondStepLift_injective hn v), Finset.card_fin]

/-- Sharpness of the wild level hypothesis $1 \le n$ in `card_diamondStepFiber_eq`: at tame base
$n = 0$ ($N = 1, p = 5$), the fiber cardinality is $p - 1 = 4 \ne 5$. -/
theorem tame_base_fiber_card_ne_p :
    (diamondStepFiber 1 5 0 1).card = 4 ∧ (diamondStepFiber 1 5 0 1).card ≠ 5 := by
  decide

/-- The cyclotomic/cusp fiber space $\mathrm{Map}((\mathbb{Z}/N p^n \mathbb{Z})^\times, D)$
representing $D \otimes_E E[(\mathbb{Z}/N p^n \mathbb{Z})^\times]$ at pro-$p$ tower level $n$. -/
abbrev TowerSpace (D : Type*) (N p n : ℕ) : Type _ :=
  DiamondUnits N p n → D

section TowerOperations

variable {E D : Type*} [Field E] [AddCommGroup D] [Module E D]

/-- Left $E$-linear Galois / diamond operator $\langle a \rangle$ on `TowerSpace D N p n`
for $a \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$, acting via $(\langle a \rangle \eta)(u) =
\eta(a^{-1} u)$. -/
def diamondTower (N p n : ℕ) (a : DiamondUnits N p n) :
    TowerSpace D N p n →ₗ[E] TowerSpace D N p n where
  toFun η u := η (a⁻¹ * u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
lemma diamondTower_apply (N p n : ℕ) (a u : DiamondUnits N p n) (η : TowerSpace D N p n) :
    diamondTower (E := E) N p n a η u = η (a⁻¹ * u) := rfl

@[scoped simp]
lemma diamondTower_one (N p n : ℕ) (η : TowerSpace D N p n) :
    diamondTower (E := E) N p n 1 η = η := by
  funext u
  simp [diamondTower]

lemma diamondTower_mul (N p n : ℕ) (a b : DiamondUnits N p n) (η : TowerSpace D N p n) :
    diamondTower (E := E) N p n (a * b) η =
      diamondTower (E := E) N p n a (diamondTower (E := E) N p n b η) := by
  funext u
  simp [diamondTower, mul_inv_rev, mul_assoc]

/-- Inflation / pullback embedding `TowerSpace D N p n →ₗ[E] TowerSpace D N p (n + 1)` along
level reduction $n + 1 \to n$. -/
def pullbackTower (N p n : ℕ) :
    TowerSpace D N p n →ₗ[E] TowerSpace D N p (n + 1) where
  toFun η u := η (diamondStepHom N p n u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
lemma pullbackTower_apply (N p n : ℕ) (η : TowerSpace D N p n)
    (u : DiamondUnits N p (n + 1)) :
    pullbackTower (E := E) N p n η u = η (diamondStepHom N p n u) := rfl

lemma diamondTower_pullbackTower (N p n : ℕ) (a : DiamondUnits N p (n + 1))
    (η : TowerSpace D N p n) :
    diamondTower (E := E) N p (n + 1) a (pullbackTower (E := E) N p n η) =
      pullbackTower (E := E) N p n
        (diamondTower (E := E) N p n (diamondStepHom N p n a) η) := by
  funext u
  simp [diamondTower, pullbackTower, map_mul, map_inv]

/-- Galois trace / corestriction $\mathrm{Tr}_{n+1/n} : D_{n+1} \to D_n$ summing over the
reduction fiber of `diamondStepHom N p n`. -/
def traceTower (N p n : ℕ) [NeZero N] [NeZero p] :
    TowerSpace D N p (n + 1) →ₗ[E] TowerSpace D N p n where
  toFun η v := ∑ u ∈ diamondStepFiber N p n v, η u
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.smul_sum]

@[scoped simp]
lemma traceTower_apply (N p n : ℕ) [NeZero N] [NeZero p]
    (η : TowerSpace D N p (n + 1)) (v : DiamondUnits N p n) :
    traceTower (E := E) N p n η v = ∑ u ∈ diamondStepFiber N p n v, η u := rfl

/-- Trace equivariance under diamond operators across $n + 1 \to n$:
$\mathrm{Tr}_{n+1/n}(\langle \tilde{a} \rangle \eta) =
\langle \pi_{n+1,n}(\tilde{a}) \rangle \mathrm{Tr}_{n+1/n}(\eta)$. -/
theorem traceTower_diamondTower (N p n : ℕ) [NeZero N] [NeZero p]
    (a : DiamondUnits N p (n + 1)) (η : TowerSpace D N p (n + 1)) :
    traceTower (E := E) N p n (diamondTower (E := E) N p (n + 1) a η) =
      diamondTower (E := E) N p n (diamondStepHom N p n a)
        (traceTower (E := E) N p n η) := by
  funext v
  simp only [traceTower_apply, diamondTower_apply]
  refine Finset.sum_bij (fun u _ ↦ a⁻¹ * u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_diamondStepFiber_iff] at hu ⊢
    rw [map_mul, map_inv, hu]
  · intro u₁ _ u₂ _ h_eq
    exact mul_left_cancel h_eq
  · intro w hw
    refine ⟨a * w, ?_, inv_mul_cancel_left a w⟩
    rw [mem_diamondStepFiber_iff] at hw ⊢
    rw [map_mul, hw, mul_inv_cancel_left]
  · intro _ _
    rfl

/-- For every wild tower level $n \ge 1$, corestriction composed with inflation multiplies by the
wild fiber degree $p$: $\mathrm{Tr}_{n+1/n}(\iota_{n,n+1}(\eta)) = p \cdot \eta$. -/
theorem traceTower_pullbackTower (N p n : ℕ) [NeZero N] [NeZero p]
    (hn : 1 ≤ n) (η : TowerSpace D N p n) :
    traceTower (E := E) N p n (pullbackTower (E := E) N p n η) = (p : E) • η := by
  funext v
  rw [traceTower_apply]
  have h_const : ∀ u ∈ diamondStepFiber N p n v,
      pullbackTower (E := E) N p n η u = η v := fun u hu ↦ by
    rw [pullbackTower_apply, (mem_diamondStepFiber_iff N p n v u).mp hu]
  rw [Finset.sum_congr rfl h_const, Finset.sum_const,
    card_diamondStepFiber_eq N p n hn v, ← Nat.cast_smul_eq_nsmul E]
  rfl

end TowerOperations

/-! ### 2. Filtered crystalline Frobenius modules and crystalline Euler operators -/

/-- Filtered crystalline Frobenius module $(D, \mathrm{Fil}^\bullet D, \varphi, \Pi_{\mathrm{hol}})$
over a field $E$ at prime $p$ and modular weight $k$, representing
$H^1_{\mathrm{dR}} \otimes \mathrm{Sym}^{k-2}$ with decreasing Hodge filtration and holomorphic
projection onto $\mathrm{Fil}^{k-1} D \subseteq \mathrm{Fil}^1 D$. -/
structure FilteredFrobeniusModule (E D : Type*) [Field E] [AddCommGroup D] [Module E D]
    (p k : ℕ) where
  /-- Invertible crystalline Frobenius automorphism $\varphi : D \xrightarrow{\sim} D$. -/
  frob : D ≃ₗ[E] D
  /-- Decreasing Hodge filtration $\mathrm{Fil}^i D \subseteq D$ ($i \in \mathbb{Z}$). -/
  fil : ℤ → Submodule E D
  /-- Antitonicity $i \le j \implies \mathrm{Fil}^j D \subseteq \mathrm{Fil}^i D$. -/
  fil_antitone : Antitone fil
  /-- Hodge splitting / projection onto holomorphic modular differentials. -/
  hodgeProj : D →ₗ[E] D
  /-- Every projected vector lies in the holomorphic step $\mathrm{Fil}^{k-1} D$. -/
  hodgeProj_mem_fil : ∀ x : D, hodgeProj x ∈ fil ((k : ℤ) - 1)
  /-- The Hodge projection restricts to the identity on $\mathrm{Fil}^1 D$. -/
  hodgeProj_eq_self : ∀ {x : D}, x ∈ fil 1 → hodgeProj x = x

section FilteredFrobeniusTheory

variable {E D : Type*} [Field E] [AddCommGroup D] [Module E D] {p k : ℕ}

lemma hodgeProj_mem_fil_of_le (M : FilteredFrobeniusModule E D p k) {i : ℤ}
    (hi : i ≤ (k : ℤ) - 1) (x : D) :
    M.hodgeProj x ∈ M.fil i :=
  M.fil_antitone hi (M.hodgeProj_mem_fil x)

lemma hodgeProj_mem_fil_one (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (x : D) :
    M.hodgeProj x ∈ M.fil 1 :=
  hodgeProj_mem_fil_of_le M (by omega) x

/-- For weight $k \ge 2$, the holomorphic Hodge projection is idempotent: $\Pi^2 = \Pi$. -/
theorem hodgeProj_idem (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) (x : D) :
    M.hodgeProj (M.hodgeProj x) = M.hodgeProj x :=
  M.hodgeProj_eq_self (hodgeProj_mem_fil_one M hk x)

/-- Across the entire critical strip $1 \le r \le k - 1$, the Hodge filtration is stationary:
$\mathrm{Fil}^r D = \mathrm{Fil}^1 D$. -/
theorem fil_critical_eq_fil_one (M : FilteredFrobeniusModule E D p k)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) :
    M.fil (r : ℤ) = M.fil 1 := by
  apply le_antisymm (M.fil_antitone (by omega))
  intro x hx
  rw [← M.hodgeProj_eq_self hx]
  exact hodgeProj_mem_fil_of_le M (by omega) x

/-- For weight $k \ge 2$, $\mathrm{Fil}^1 D$ coincides with the range of `hodgeProj`. -/
theorem fil_one_eq_range_hodgeProj (M : FilteredFrobeniusModule E D p k) (hk : 2 ≤ k) :
    M.fil 1 = LinearMap.range M.hodgeProj := by
  ext x
  exact ⟨fun hx ↦ ⟨x, M.hodgeProj_eq_self hx⟩, fun ⟨y, hy⟩ ↦ hy ▸ hodgeProj_mem_fil_one M hk y⟩

/-- The syntomic mapping-cone operator $1 - p^{-r} \varphi \in \mathrm{End}_E(D)$ at twist $r$. -/
def synConeOp (M : FilteredFrobeniusModule E D p k) (r : ℕ) : D →ₗ[E] D :=
  LinearMap.id - ((p : E) ^ r)⁻¹ • M.frob.toLinearMap

@[scoped simp]
lemma synConeOp_apply (M : FilteredFrobeniusModule E D p k) (r : ℕ) (x : D) :
    synConeOp M r x = x - ((p : E) ^ r)⁻¹ • M.frob x := rfl

/-- The dual crystalline Euler-factor operator $1 - p^{r-1} \varphi^{-1} \in \mathrm{End}_E(D)$
at critical twist $r$. -/
def crisEulerOp (M : FilteredFrobeniusModule E D p k) (r : ℕ) : D →ₗ[E] D :=
  LinearMap.id - ((p : E) ^ (r - 1)) • M.frob.symm.toLinearMap

@[scoped simp]
lemma crisEulerOp_apply (M : FilteredFrobeniusModule E D p k) (r : ℕ) (x : D) :
    crisEulerOp M r x = x - ((p : E) ^ (r - 1)) • M.frob.symm x := rfl

lemma synConeOp_comm_frob (M : FilteredFrobeniusModule E D p k) (r : ℕ) (x : D) :
    synConeOp M r (M.frob x) = M.frob (synConeOp M r x) := by
  simp [synConeOp]

lemma synConeOp_comm_crisEulerOp (M : FilteredFrobeniusModule E D p k) (r s : ℕ) (x : D) :
    synConeOp M r (crisEulerOp M s x) = crisEulerOp M s (synConeOp M r x) := by
  simp only [synConeOp_apply, crisEulerOp_apply, map_sub, map_smul, smul_sub]
  rw [M.frob.apply_symm_apply, M.frob.symm_apply_apply, smul_comm]
  abel

/-- Poincaré-duality adjointness of crystalline Euler operators: for any $E$-bilinear pairing
$B : D \times D \to E$ satisfying $B(\varphi x, \varphi y) = p^{k-1} B(x, y)$ and any critical
twist $1 \le r \le k - 1$, $1 - p^{r-1} \varphi^{-1}$ is the adjoint of
$1 - p^{-(k-r)} \varphi$. -/
theorem deRham_pairing_crisEulerOp_eq_synConeOp_dual [CharZero E] [NeZero p]
    (M : FilteredFrobeniusModule E D p k) (B : D →ₗ[E] D →ₗ[E] E)
    (hB : ∀ x y : D, B (M.frob x) (M.frob y) = (p : E) ^ (k - 1) * B x y)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (x y : D) :
    B (crisEulerOp M r x) y = B x (synConeOp M (k - r) y) := by
  simp only [crisEulerOp_apply, synConeOp_apply, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  have h_frob_inv : B x (M.frob y) = (p : E) ^ (k - 1) * B (M.frob.symm x) y := by
    have h_step := hB (M.frob.symm x) y
    rw [M.frob.apply_symm_apply] at h_step
    exact h_step
  rw [h_frob_inv, ← mul_assoc]
  congr 1
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h_exp : k - 1 = (k - r) + (r - 1) := by omega
  rw [h_exp, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (k - r) hp_ne), one_mul]

/-- Syntomic invertibility at twist $r$: $1 - p^{-r} \varphi$ is bijective on $D$. -/
def IsSyntomicInvertible (M : FilteredFrobeniusModule E D p k) (r : ℕ) : Prop :=
  Function.Bijective (synConeOp M r)

/-- Canonical resolvent $(1 - p^{-r} \varphi)^{-1} : D \xrightarrow{\sim} D$ when
`IsSyntomicInvertible M r` holds. -/
noncomputable def synResolvent (M : FilteredFrobeniusModule E D p k) (r : ℕ)
    (hinv : IsSyntomicInvertible M r) : D ≃ₗ[E] D :=
  (LinearEquiv.ofBijective (synConeOp M r) hinv).symm

lemma synConeOp_synResolvent (M : FilteredFrobeniusModule E D p k) (r : ℕ)
    (hinv : IsSyntomicInvertible M r) (x : D) :
    synConeOp M r (synResolvent M r hinv x) = x :=
  (LinearEquiv.ofBijective (synConeOp M r) hinv).apply_symm_apply x

lemma synResolvent_synConeOp (M : FilteredFrobeniusModule E D p k) (r : ℕ)
    (hinv : IsSyntomicInvertible M r) (x : D) :
    synResolvent M r hinv (synConeOp M r x) = x :=
  (LinearEquiv.ofBijective (synConeOp M r) hinv).symm_apply_apply x

/-- Key Frobenius-shift cancellation identity: for $r \ge 1$,
$(1 - p^{-r}\varphi)(p^{r-1}\varphi^{-1}\omega) = p^{r-1}\varphi^{-1}\omega - p^{-1}\omega$. -/
theorem synConeOp_frob_symm_pow [CharZero E] [NeZero p]
    (M : FilteredFrobeniusModule E D p k) {r : ℕ} (hr : 1 ≤ r) (ω : D) :
    synConeOp M r (((p : E) ^ (r - 1)) • M.frob.symm ω) =
      ((p : E) ^ (r - 1)) • M.frob.symm ω - (p : E)⁻¹ • ω := by
  rw [synConeOp_apply, map_smul, M.frob.apply_symm_apply, smul_smul]
  congr 2
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h_pow : (p : E) ^ r = (p : E) ^ (r - 1) * (p : E) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_add, pow_one]
  rw [h_pow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero (r - 1) hp_ne), mul_one]

/-- Any nonzero $\varphi$-eigenvector of eigenvalue $p^r$ obstructs `IsSyntomicInvertible M r`. -/
theorem not_isSyntomicInvertible_of_frob_eigenvector [CharZero E] [NeZero p]
    (M : FilteredFrobeniusModule E D p k) (r : ℕ) {v : D} (hv : v ≠ 0)
    (heig : M.frob v = ((p : E) ^ r) • v) :
    ¬ IsSyntomicInvertible M r := by
  intro hinv
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h_zero : synConeOp M r v = 0 := by
    rw [synConeOp_apply, heig, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero r hp_ne), one_smul, sub_self]
  exact hv (hinv.1 (h_zero.trans (map_zero (synConeOp M r)).symm))

/-- Explicit polynomial Eichler–Shimura resolvent criterion: if
$\varphi^2(x) - a_p \varphi(x) + \varepsilon_p p^{k-1} x = 0$ on $D$ and
$p^{2r} - a_p p^r + \varepsilon_p p^{k-1} \ne 0$, then `IsSyntomicInvertible M r` holds. -/
theorem isSyntomicInvertible_of_quad_hecke [CharZero E] [NeZero p]
    (M : FilteredFrobeniusModule E D p k) (r : ℕ) (a_p eps_p : E)
    (h_quad : ∀ x : D,
      M.frob (M.frob x) - a_p • M.frob x + (eps_p * (p : E) ^ (k - 1)) • x = 0)
    (h_euler : (p : E) ^ (2 * r) - a_p * (p : E) ^ r + eps_p * (p : E) ^ (k - 1) ≠ 0) :
    IsSyntomicInvertible M r := by
  have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpr_ne : (p : E) ^ r ≠ 0 := pow_ne_zero r hp_ne
  let δ : E := (p : E) ^ (2 * r) - a_p * (p : E) ^ r + eps_p * (p : E) ^ (k - 1)
  let R : D →ₗ[E] D :=
    δ⁻¹ • (((p : E) ^ (2 * r) - a_p * (p : E) ^ r) • LinearMap.id +
      ((p : E) ^ r) • M.frob.toLinearMap)
  have h_prod : ∀ x : D,
      synConeOp M r (((p : E) ^ (2 * r) - a_p * (p : E) ^ r) • x + ((p : E) ^ r) • M.frob x) =
        δ • x := by
    intro x
    simp only [synConeOp_apply, map_add, map_smul, smul_sub]
    have h_frob2 : M.frob (M.frob x) = a_p • M.frob x - (eps_p * (p : E) ^ (k - 1)) • x := by
      have hq := h_quad x
      calc M.frob (M.frob x)
          = (M.frob (M.frob x) - a_p • M.frob x + (eps_p * (p : E) ^ (k - 1)) • x) +
              a_p • M.frob x - (eps_p * (p : E) ^ (k - 1)) • x := by abel
        _ = a_p • M.frob x - (eps_p * (p : E) ^ (k - 1)) • x := by rw [hq, zero_add]
    have h_p2r : ((p : E) ^ (2 * r) - a_p * (p : E) ^ r) * ((p : E) ^ r)⁻¹ =
        (p : E) ^ r - a_p := by
      field_simp
      ring
    rw [smul_smul, h_p2r, smul_smul, mul_inv_cancel₀ hpr_ne, one_smul, h_frob2]
    simp only [δ, sub_smul, add_smul]
    abel
  have h_right : ∀ x : D, synConeOp M r (R x) = x := fun x ↦ by
    change synConeOp M r (δ⁻¹ •
      (((p : E) ^ (2 * r) - a_p * (p : E) ^ r) • x + ((p : E) ^ r) • M.frob x)) = x
    rw [map_smul, h_prod x, smul_smul, inv_mul_cancel₀ h_euler, one_smul]
  have h_left : ∀ x : D, R (synConeOp M r x) = x := fun x ↦ by
    have h_comm : R (synConeOp M r x) = synConeOp M r (R x) := by
      simp only [R, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, map_smul, map_add, synConeOp_comm_frob]
    rw [h_comm, h_right x]
  exact ⟨Function.LeftInverse.injective h_left, Function.RightInverse.surjective h_right⟩

/-- Morphism of filtered crystalline Frobenius modules (such as a Hecke operator $T_\ell$ or
$U_p$), commuting with $\varphi$, preserving the Hodge filtration, and intertwining `hodgeProj`. -/
structure FilteredFrobeniusHom {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] (M₁ : FilteredFrobeniusModule E D₁ p k)
    (M₂ : FilteredFrobeniusModule E D₂ p k) where
  /-- Underlying $E$-linear map $D_1 \to D_2$. -/
  toLinearMap : D₁ →ₗ[E] D₂
  /-- Commutation with crystalline Frobenius $\varphi$. -/
  comm_frob : ∀ x : D₁, toLinearMap (M₁.frob x) = M₂.frob (toLinearMap x)
  /-- Preservation of every Hodge filtration step $\mathrm{Fil}^i$. -/
  map_fil : ∀ (i : ℤ) {x : D₁}, x ∈ M₁.fil i → toLinearMap x ∈ M₂.fil i
  /-- Commutation with the holomorphic Hodge projection. -/
  comm_hodgeProj : ∀ x : D₁, toLinearMap (M₁.hodgeProj x) = M₂.hodgeProj (toLinearMap x)

/-- Identity morphism of a filtered Frobenius module. -/
def FilteredFrobeniusHom.id (M : FilteredFrobeniusModule E D p k) :
    FilteredFrobeniusHom M M :=
  ⟨LinearMap.id, fun _ ↦ rfl, fun _ _ hx ↦ hx, fun _ ↦ rfl⟩

/-- Scalar endomorphism $c \cdot \mathrm{id}_D$ as a `FilteredFrobeniusHom`. -/
def scalarFilteredHom (M : FilteredFrobeniusModule E D p k) (c : E) :
    FilteredFrobeniusHom M M where
  toLinearMap := c • LinearMap.id
  comm_frob _ := by simp
  map_fil i _ hx := (M.fil i).smul_mem c hx
  comm_hodgeProj _ := by simp

lemma FilteredFrobeniusHom.comm_frob_symm {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂) (x : D₁) :
    f.toLinearMap (M₁.frob.symm x) = M₂.frob.symm (f.toLinearMap x) := by
  apply M₂.frob.injective
  rw [M₂.frob.apply_symm_apply, ← f.comm_frob, M₁.frob.apply_symm_apply]

lemma FilteredFrobeniusHom.comm_synConeOp {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂) (r : ℕ) (x : D₁) :
    f.toLinearMap (synConeOp M₁ r x) = synConeOp M₂ r (f.toLinearMap x) := by
  simp [synConeOp, f.comm_frob]

lemma FilteredFrobeniusHom.comm_synResolvent {D₁ D₂ : Type*} [AddCommGroup D₁] [Module E D₁]
    [AddCommGroup D₂] [Module E D₂] {M₁ : FilteredFrobeniusModule E D₁ p k}
    {M₂ : FilteredFrobeniusModule E D₂ p k} (f : FilteredFrobeniusHom M₁ M₂) (r : ℕ)
    (h₁ : IsSyntomicInvertible M₁ r) (h₂ : IsSyntomicInvertible M₂ r) (x : D₁) :
    f.toLinearMap (synResolvent M₁ r h₁ x) = synResolvent M₂ r h₂ (f.toLinearMap x) := by
  apply h₂.1
  rw [synConeOp_synResolvent, ← f.comm_synConeOp, synConeOp_synResolvent]

end FilteredFrobeniusTheory

/-! ### 3. Companion eigenform filtered Frobenius modules and concrete realizations -/

section EigenformRealizations

/-- Two-step Hodge filtration jumping from $\top$ ($i \le 0$) to a submodule $S$
($1 \le i \le k - 1$) to $\bot$ ($i \ge k$). -/
def twoStepFil {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (S : Submodule E V) (k : ℕ) (i : ℤ) : Submodule E V :=
  if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then S else ⊥

lemma twoStepFil_antitone {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (S : Submodule E V) (k : ℕ) : Antitone (twoStepFil S k) := by
  intro i j hij v hv
  dsimp only [twoStepFil] at hv ⊢
  by_cases hi0 : i ≤ 0
  · simp [hi0]
  · by_cases hik : i ≤ (k : ℤ) - 1
    · by_cases hj0 : j ≤ 0
      · omega
      · by_cases hjk : j ≤ (k : ℤ) - 1
        · simpa [hi0, hik, hj0, hjk] using hv
        · simp only [hj0, hjk, ↓reduceIte, Submodule.mem_bot] at hv
          subst hv
          simp [hi0, hik]
    · have hj0 : ¬ j ≤ 0 := by omega
      have hjk : ¬ j ≤ (k : ℤ) - 1 := by omega
      simpa [hi0, hik, hj0, hjk] using hv

lemma mem_twoStepFil_iff {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (S : Submodule E V) (k : ℕ) {i : ℤ} (hi0 : 0 < i) (hik : i ≤ (k : ℤ) - 1) (v : V) :
    v ∈ twoStepFil S k i ↔ v ∈ S := by
  have hi_not_le : ¬ i ≤ 0 := by omega
  simp [twoStepFil, hi_not_le, hik]

/-- General rank-$2$ companion-matrix filtered Frobenius module over $E$ for a weight-$k$
eigenform with Hecke eigenvalue $a_p \in E$ and Nebentypus $\varepsilon_p \ne 0$, carrying
$\varphi(v_0, v_1) = (-\varepsilon_p p^{k-1} v_1, v_0 + a_p v_1)$ and holomorphic line
$\mathrm{Fil}^1 = \dots = \mathrm{Fil}^{k-1} = E \cdot (1, 0)$. -/
noncomputable def eigenformFilteredModule (E : Type*) [Field E] [CharZero E]
    (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0) :
    FilteredFrobeniusModule E (Fin 2 → E) p k where
  frob :=
    let c : E := eps_p * (p : E) ^ (k - 1)
    { toFun := fun v ↦ ![-c * v 1, v 0 + a_p * v 1]
      map_add' := fun v w ↦ by
        ext i
        fin_cases i
        · dsimp
          ring
        · dsimp
          ring
      map_smul' := fun s v ↦ by
        ext i
        fin_cases i
        · dsimp
          ring
        · dsimp
          ring
      invFun := fun w ↦ ![w 1 + a_p * (c⁻¹ * w 0), -c⁻¹ * w 0]
      left_inv := fun v ↦ by
        have hc : c ≠ 0 :=
          mul_ne_zero heps (pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr (NeZero.ne p)))
        ext i
        fin_cases i
        · dsimp
          field_simp [hc]
          ring
        · dsimp
          field_simp [hc]
      right_inv := fun w ↦ by
        have hc : c ≠ 0 :=
          mul_ne_zero heps (pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr (NeZero.ne p)))
        ext i
        fin_cases i
        · dsimp
          field_simp [hc]
        · dsimp
          field_simp [hc]
          ring }
  fil := twoStepFil (LinearMap.ker (LinearMap.proj (R := E) (φ := fun _ : Fin 2 ↦ E) 1)) k
  fil_antitone := twoStepFil_antitone _ k
  hodgeProj :=
    { toFun := fun v ↦ ![v 0, 0]
      map_add' := fun v w ↦ by
        ext i
        fin_cases i
        · rfl
        · simp
      map_smul' := fun s v ↦ by
        ext i
        fin_cases i
        · rfl
        · simp }
  hodgeProj_mem_fil _ := by
    have hk0 : ¬ ((k : ℤ) - 1 ≤ 0) := by omega
    simp [twoStepFil, hk0]
  hodgeProj_eq_self {x} hx := by
    have h10 : ¬ ((1 : ℤ) ≤ 0) := by omega
    have h1k : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
    simp only [twoStepFil, h10, h1k, ↓reduceIte, LinearMap.mem_ker, LinearMap.proj_apply] at hx
    ext i
    fin_cases i
    · rfl
    · exact hx.symm

lemma eigenformFilteredModule_quad_hecke (E : Type*) [Field E] [CharZero E]
    (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p eps_p : E) (heps : eps_p ≠ 0) (v : Fin 2 → E) :
    let M := eigenformFilteredModule E p k hk a_p eps_p heps
    M.frob (M.frob v) - a_p • M.frob v + (eps_p * (p : E) ^ (k - 1)) • v = 0 := by
  intro M
  ext i
  fin_cases i
  · dsimp [M, eigenformFilteredModule]
    ring
  · dsimp [M, eigenformFilteredModule]
    ring

/-- Rank-$1$ holomorphic filtered Frobenius module on $E$ with $\varphi(x) = \alpha x$
($\alpha \ne 0$) and $\mathrm{Fil}^1 = \dots = \mathrm{Fil}^{k-1} = E$. -/
noncomputable def holomorphicRank1Module (E : Type*) [Field E] (p k : ℕ)
    (α : E) (hα : α ≠ 0) :
    FilteredFrobeniusModule E E p k where
  frob :=
    { toFun := fun x ↦ α * x
      map_add' := fun x y ↦ mul_add α x y
      map_smul' := fun _ _ ↦ by
        dsimp
        ring
      invFun := fun y ↦ α⁻¹ * y
      left_inv := fun x ↦ inv_mul_cancel_left₀ hα x
      right_inv := fun y ↦ mul_inv_cancel_left₀ hα y }
  fil i := if i ≤ (k : ℤ) - 1 then ⊤ else ⊥
  fil_antitone := by
    intro i j hij x hx
    by_cases hi : i ≤ (k : ℤ) - 1
    · simp [hi]
    · have hj : ¬ j ≤ (k : ℤ) - 1 := by omega
      simpa [hi, hj] using hx
  hodgeProj := LinearMap.id
  hodgeProj_mem_fil _ := by simp
  hodgeProj_eq_self {_} _ := rfl

lemma mem_holomorphicRank1Module_fil_of_le (E : Type*) [Field E] (p k : ℕ)
    (α : E) (hα : α ≠ 0) {i : ℤ} (hi : i ≤ (k : ℤ) - 1) (x : E) :
    x ∈ (holomorphicRank1Module E p k α hα).fil i := by
  simp [holomorphicRank1Module, hi]

@[scoped simp]
lemma holomorphicRank1Module_frob_apply (E : Type*) [Field E] (p k : ℕ)
    (α : E) (hα : α ≠ 0) (x : E) :
    (holomorphicRank1Module E p k α hα).frob x = α * x := rfl

/-- Concrete Producer #1: 2-dimensional crystalline realization for an ordinary weight-$2$
eigenform at $p = 5$ ($a_5 = 1, \varepsilon_5 = 1$, e.g. $X_0(11)$). -/
noncomputable def ordinaryWeight2Mod5 : FilteredFrobeniusModule ℚ (Fin 2 → ℚ) 5 2 :=
  eigenformFilteredModule ℚ 5 2 (by norm_num) 1 1 one_ne_zero

@[scoped simp]
lemma mem_ordinaryWeight2Mod5_fil_one (v : Fin 2 → ℚ) :
    v ∈ ordinaryWeight2Mod5.fil 1 ↔ v 1 = 0 := by
  simp [ordinaryWeight2Mod5, eigenformFilteredModule, twoStepFil]

@[scoped simp]
lemma ordinaryWeight2Mod5_hodgeProj_zero (v : Fin 2 → ℚ) :
    ordinaryWeight2Mod5.hodgeProj v 0 = v 0 := rfl

@[scoped simp]
lemma ordinaryWeight2Mod5_frob_symm_zero (w : Fin 2 → ℚ) :
    ordinaryWeight2Mod5.frob.symm w 0 = w 1 + (5 : ℚ)⁻¹ * w 0 := by
  dsimp [ordinaryWeight2Mod5, eigenformFilteredModule]
  ring

/-- Explicit $2 \times 2$ rational matrix of $I - 5^{-1}\varphi$ on `ordinaryWeight2Mod5`. -/
def ordinaryMod5ConeMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 1], ![-(1 / 5 : ℚ), (4 / 5 : ℚ)]]

/-- Explicit $2 \times 2$ inverse matrix of `ordinaryMod5ConeMatrix` with determinant $1$ and
`IsSyntomicInvertible ordinaryWeight2Mod5 1`. -/
theorem ordinaryWeight2Mod5_matrix_and_invertible :
    ordinaryMod5ConeMatrix.det = 1 ∧
      ordinaryMod5ConeMatrix * Matrix.of ![![(4 / 5 : ℚ), -1], ![(1 / 5 : ℚ), 1]] = 1 ∧
      (∀ v : Fin 2 → ℚ, synConeOp ordinaryWeight2Mod5 1 v = ordinaryMod5ConeMatrix.mulVec v) ∧
      IsSyntomicInvertible ordinaryWeight2Mod5 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    norm_num [ordinaryMod5ConeMatrix]
  · ext i j
    fin_cases i
    · fin_cases j
      · norm_num [ordinaryMod5ConeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [ordinaryMod5ConeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · norm_num [ordinaryMod5ConeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · norm_num [ordinaryMod5ConeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · intro v
    ext i
    fin_cases i
    · dsimp [synConeOp, ordinaryWeight2Mod5, eigenformFilteredModule, ordinaryMod5ConeMatrix,
        Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      norm_num
      ring
    · dsimp [synConeOp, ordinaryWeight2Mod5, eigenformFilteredModule, ordinaryMod5ConeMatrix,
        Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      norm_num
      ring
  · apply isSyntomicInvertible_of_quad_hecke ordinaryWeight2Mod5 1 1 1
    · exact eigenformFilteredModule_quad_hecke ℚ 5 2 (by norm_num) 1 1 one_ne_zero
    · norm_num

/-- Concrete Producer #2: 2-dimensional supersingular weight-$4$ crystalline realization at
$p = 3$ with $a_3 = 0, \varepsilon_3 = 1$ ($\varphi^2 + 27 I = 0$). -/
noncomputable def supersingularWeight4Mod3 : FilteredFrobeniusModule ℚ (Fin 2 → ℚ) 3 4 :=
  eigenformFilteredModule ℚ 3 4 (by norm_num) 0 1 one_ne_zero

@[scoped simp]
lemma mem_supersingularWeight4Mod3_fil_three (v : Fin 2 → ℚ) :
    v ∈ supersingularWeight4Mod3.fil 3 ↔ v 1 = 0 := by
  simp [supersingularWeight4Mod3, eigenformFilteredModule, twoStepFil]

@[scoped simp]
lemma supersingularWeight4Mod3_hodgeProj_zero (v : Fin 2 → ℚ) :
    supersingularWeight4Mod3.hodgeProj v 0 = v 0 := rfl

@[scoped simp]
lemma supersingularWeight4Mod3_hodgeProj_one (v : Fin 2 → ℚ) :
    supersingularWeight4Mod3.hodgeProj v 1 = 0 := rfl

@[scoped simp]
lemma supersingularWeight4Mod3_frob_symm_zero (w : Fin 2 → ℚ) :
    supersingularWeight4Mod3.frob.symm w 0 = w 1 := by
  dsimp [supersingularWeight4Mod3, eigenformFilteredModule]
  ring

/-- Syntomic invertibility of `supersingularWeight4Mod3` at all critical twists $r = 1, 2, 3$. -/
theorem isSyntomicInvertible_supersingularWeight4Mod3 {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 3) :
    IsSyntomicInvertible supersingularWeight4Mod3 r := by
  apply isSyntomicInvertible_of_quad_hecke supersingularWeight4Mod3 r 0 1
  · exact eigenformFilteredModule_quad_hecke ℚ 3 4 (by norm_num) 0 1 one_ne_zero
  · interval_cases r
    · norm_num
    · norm_num
    · norm_num

/-- Concrete closed endomorphism #1 of `ordinaryWeight2Mod5` scaling by the prime $5$. -/
noncomputable def ordinaryMod5HeckeEnd :
    FilteredFrobeniusHom ordinaryWeight2Mod5 ordinaryWeight2Mod5 :=
  scalarFilteredHom ordinaryWeight2Mod5 5

/-- Concrete closed endomorphism #2 of `supersingularWeight4Mod3` scaling by $-3$. -/
noncomputable def supersingularMod3TwistEnd :
    FilteredFrobeniusHom supersingularWeight4Mod3 supersingularWeight4Mod3 :=
  scalarFilteredHom supersingularWeight4Mod3 (-3)

/-- Closed ground witness #1: `ordinaryWeight2Mod5` is syntomically invertible at $r = 1$. -/
theorem isSyntomicInvertible_ordinaryWeight2Mod5_one :
    IsSyntomicInvertible ordinaryWeight2Mod5 1 :=
  ordinaryWeight2Mod5_matrix_and_invertible.2.2.2

/-- Closed ground witness #2: `supersingularWeight4Mod3` is syntomically invertible at $r = 2$. -/
theorem isSyntomicInvertible_supersingularWeight4Mod3_two :
    IsSyntomicInvertible supersingularWeight4Mod3 2 :=
  isSyntomicInvertible_supersingularWeight4Mod3 (by omega) (by omega)

/-- **Exceptional Eigenvalue Obstruction ($\alpha_p = p^r$)**: when
$a_p = p^r + p^{k-1-r}$ ($1 \le r \le k - 1$), the crystalline Frobenius eigenvalue
$\alpha_p = p^r$ yields an explicit nonzero vector $v_{\mathrm{bad}} = (-p^{k-1-r}, 1)$
with $(1 - p^{-r}\varphi)(v_{\mathrm{bad}}) = 0$ and `¬ IsSyntomicInvertible`. -/
theorem exceptional_eigenvalue_not_syntomicInvertible (p k r : ℕ) [NeZero p]
    (hk : 2 ≤ k) (hr2 : r ≤ k - 1) :
    let M := eigenformFilteredModule ℚ p k hk
      ((p : ℚ) ^ r + (p : ℚ) ^ (k - 1 - r)) 1 one_ne_zero
    let v_bad : Fin 2 → ℚ := ![-(p : ℚ) ^ (k - 1 - r), 1]
    v_bad ≠ 0 ∧ M.frob v_bad = ((p : ℚ) ^ r) • v_bad ∧ ¬ IsSyntomicInvertible M r := by
  intro M v_bad
  have hv_ne : v_bad ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [v_bad] at h1
  have heig : M.frob v_bad = ((p : ℚ) ^ r) • v_bad := by
    ext i
    fin_cases i
    · dsimp [M, v_bad, eigenformFilteredModule]
      have hexp : k - 1 = r + (k - 1 - r) := by omega
      conv_lhs => rw [hexp, pow_add]
      ring
    · dsimp [M, v_bad, eigenformFilteredModule]
      ring
  exact ⟨hv_ne, heig, not_isSyntomicInvertible_of_frob_eigenvector M r hv_ne heig⟩

end EigenformRealizations

end NumberTheory.SyntomicLogKernel
