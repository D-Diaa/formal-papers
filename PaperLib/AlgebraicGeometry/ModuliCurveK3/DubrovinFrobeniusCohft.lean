module
public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.PotentialRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dubrovin Frobenius Manifolds, WDVV Potentiality, and Kontsevich–Manin CohFTs

Formalizes Kontsevich–Manin cohomological field theories (CohFTs), formal Dubrovin Frobenius
manifolds, the Dubrovin deformed flat pencil connection, the equivalence between degree-zero CohFTs
and two-dimensional topological quantum field theories (commutative Frobenius algebras) with
semisimple idempotent diagonalization, and the Hodge bundle Chern-class CohFT under standard Lean
axioms (`keelMidEquiv`, `keelSplitEquiv`, `tensorBilinearLift`, `hodgeChernPoly`, `cohftHomogPoly`,
`dubrovinQuad`, `formalPrepotentialOfTensor`, `frobPairing`).
-/

@[expose] public section
open scoped BigOperators TensorProduct Matrix
open PaperLib.AlgebraicGeometry Finset
universe u v w
namespace AlgebraicGeometry.ModuliCurveK3

/-! ### 1. Combinatorial Partition Equivalences for Keel's Genus-Zero Boundary Relation -/
/-- Auxiliary sum-type shuffle `(Fin 2 ⊕ S) ⊕ (Fin 2 ⊕ Sᶜ) ≃ Fin 4 ⊕ Fin m` along `π` and `S`. -/
def keelMidEquiv (π : Equiv.Perm (Fin 4)) {m : ℕ} (S : Finset (Fin m)) : (Fin 2 ⊕ {x : Fin m // x ∈
  S}) ⊕ (Fin 2 ⊕ {x : Fin m // x ∉ S}) ≃ Fin 4 ⊕ Fin m where
  toFun
    | .inl (.inl a) => .inl (π ((finSumFinEquiv (m := 2) (n := 2)) (.inl a)))
    | .inl (.inr x) => .inr x.1
    | .inr (.inl a) => .inl (π ((finSumFinEquiv (m := 2) (n := 2)) (.inr a)))
    | .inr (.inr y) => .inr y.1
  invFun
    | .inl q => match (finSumFinEquiv (m := 2) (n := 2)).symm (π.symm q) with
      | .inl a => .inl (.inl a)
      | .inr a => .inr (.inl a)
    | .inr k => if hk : k ∈ S then .inl (.inr ⟨k, hk⟩) else .inr (.inr ⟨k, hk⟩)
  left_inv
    | .inl (.inl _) | .inr (.inl _) => by simp
    | .inl (.inr ⟨_, hk⟩) | .inr (.inr ⟨_, hk⟩) => by simp [hk]
  right_inv
    | .inl q => by
      dsimp only; generalize h : (finSumFinEquiv (m := 2) (n := 2)).symm (π.symm q) = s
      have hs : (finSumFinEquiv (m := 2) (n := 2)) s = π.symm q := by
        rw [← h, Equiv.apply_symm_apply]
      rcases s with a | a <;> simp [hs]
    | .inr k => by by_cases hk : k ∈ S <;> simp [hk]
/-- Canonical bijection splitting `Fin ((2 + S.card) + (2 + Sᶜ.card))` into `Fin (4 + m)`. -/
noncomputable def keelSplitEquiv (π : Equiv.Perm (Fin 4)) {m : ℕ} (S : Finset (Fin m)) : Fin ((2 +
  S.card) + (2 + Sᶜ.card)) ≃ Fin (4 + m) := finSumFinEquiv.symm.trans <| (Equiv.sumCongr
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) S.equivFin.symm))
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Sᶜ.equivFin.symm.trans
  (Equiv.subtypeEquivRight fun _ ↦ mem_compl))))).trans <| (keelMidEquiv π S).trans finSumFinEquiv
private theorem append_comp_keelSplitEquiv {α : Type*} (π : Equiv.Perm (Fin 4)) {m : ℕ} (S : Finset
  (Fin m)) (v₄ : Fin 4 → α) (c : Fin m → α) : Fin.append v₄ c ∘ keelSplitEquiv π S = Fin.append
  (Fin.append ![v₄ (π 0), v₄ (π 1)] (fun i ↦ c (S.equivFin.symm i))) (Fin.append ![v₄ (π 2), v₄ (π
  3)] (fun j ↦ c (Sᶜ.equivFin.symm j))) := by
  ext k; obtain ⟨k₁ | k₂, rfl⟩ := finSumFinEquiv.surjective k
  · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective k₁
    · fin_cases a <;>
        simp [keelSplitEquiv, keelMidEquiv, finSumFinEquiv_apply_left, Fin.append_left] <;> rfl
    · simp [keelSplitEquiv, keelMidEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right]
  · obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective k₂
    · fin_cases a <;> simp [keelSplitEquiv, keelMidEquiv, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right] <;> rfl
    · simp [keelSplitEquiv, keelMidEquiv, finSumFinEquiv_apply_right, Fin.append_right]

/-! ### 2. Stable-Curve Moduli Cohomology Operad and Splitting-Principle Hodge Realization -/
/-- Bilinear tensor lift `(a ⊗ₜ b) ↦ f₁ a * f₂ b` for `R`-linear functionals on `A` and `B`. -/
def tensorBilinearLift {R : Type u} [CommRing R] {A B : Type w} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] (f₁ : A →ₗ[R] R) (f₂ : B →ₗ[R] R) : (A ⊗[R] B) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun a b ↦ f₁ a * f₂ b)
  (fun _ _ _ ↦ by rw [map_add, add_mul])
  (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
  (fun _ _ _ ↦ by rw [map_add, mul_add])
  (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
/-- Evaluation of `tensorBilinearLift` on a pure tensor `a ⊗ₜ b`. -/
@[simp, grind =]
theorem tensorBilinearLift_tmul {R : Type u} [CommRing R] {A B : Type w} [AddCommGroup A] [Module R
  A] [AddCommGroup B] [Module R B] (f₁ : A →ₗ[R] R) (f₂ : B →ₗ[R] R) (a : A) (b : B) :
  tensorBilinearLift f₁ f₂ (a ⊗ₜ[R] b) = f₁ a * f₂ b := rfl
/-- Stable-curve moduli cohomology operad `H^•(M̄_{g, n}; R)` with clutching and Hodge classes. -/
structure ModuliCurveCohomology (R : Type u) [CommRing R] where
  /-- Cohomology carrier `H^•(M̄_{g, n}; R)` at genus `g` and `n` marked points. -/
  carrier : ℕ → ℕ → Type w
  /-- Commutative ring structure on `carrier g n`. -/
  [instCommRing : ∀ g n, CommRing (carrier g n)]
  /-- `R`-algebra structure on `carrier g n`. -/
  [instAlgebra : ∀ g n, Algebra R (carrier g n)]
  /-- Degree-zero projection `H^•(M̄_{g, n}; R) →ₐ[R] R`. -/
  degZeroProj : ∀ g n, carrier g n →ₐ[R] R
  /-- Fundamental-class evaluation `∫_{M̄_{g, n}} : H^•(M̄_{g, n}; R) →ₗ[R] R`. -/
  topIntegral : ∀ g n, carrier g n →ₗ[R] R
  /-- Marking-reindexing algebra equivalence along any bijection `Fin n₁ ≃ Fin n₂`. -/
  reindexPullback : ∀ {g n₁ n₂}, (Fin n₁ ≃ Fin n₂) → (carrier g n₁ ≃ₐ[R] carrier g n₂)
  /-- Separating clutching pullback `ξ_sep^* : H^•(M̄_{g₁+g₂, n₁+n₂}) → H^• ⊗ H^•`. -/
  sepPullback : ∀ g₁ g₂ n₁ n₂, carrier (g₁ + g₂) (n₁ + n₂) →ₐ[R] (carrier g₁ (n₁ + 1) ⊗[R] carrier
    g₂ (n₂ + 1))
  /-- Non-separating clutching pullback `ξ_irr^* : H^•(M̄_{g+1, n}) → H^•(M̄_{g, n+2})`. -/
  irrPullback : ∀ g n, carrier (g + 1) n →ₐ[R] carrier g (n + 2)
  /-- Forgetful morphism pullback `π^* : H^•(M̄_{g, n}) → H^•(M̄_{g, n+1})`. -/
  forgetPullback : ∀ g n, carrier g n →ₐ[R] carrier g (n + 1)
  /-- `k`-th Chern class `λ_k = c_k(𝔼)` of the rank-`g` Hodge bundle. -/
  hodgeLambda : ∀ g n (_ : ℕ), carrier g n
  /-- Identity marking-reindexing law. -/
  reindexPullback_refl : ∀ g n, reindexPullback (g := g) (Equiv.refl (Fin n)) = AlgEquiv.refl
  /-- Transitivity of `reindexPullback`. -/
  reindexPullback_trans : ∀ {g n₁ n₂ n₃} (e₁ : Fin n₁ ≃ Fin n₂) (e₂ : Fin n₂ ≃ Fin n₃) (x : carrier
    g n₁), reindexPullback (e₁.trans e₂) x = reindexPullback e₂ (reindexPullback e₁ x)
  /-- Degree-zero projection is invariant under `reindexPullback`. -/
  degZeroProj_reindexPullback : ∀ {g n₁ n₂} (e : Fin n₁ ≃ Fin n₂) (x : carrier g n₁), degZeroProj g
    n₂ (reindexPullback e x) = degZeroProj g n₁ x
  /-- Degree-zero projection commutes with separating clutching pullback. -/
  degZeroProj_sepPullback : ∀ g₁ g₂ n₁ n₂ (x : carrier (g₁ + g₂) (n₁ + n₂)), tensorBilinearLift
    (degZeroProj g₁ (n₁ + 1)).toLinearMap (degZeroProj g₂ (n₂ + 1)).toLinearMap (sepPullback g₁ g₂
    n₁ n₂ x) = degZeroProj (g₁ + g₂) (n₁ + n₂) x
  /-- Degree-zero projection commutes with non-separating clutching pullback. -/
  degZeroProj_irrPullback : ∀ g n (x : carrier (g + 1) n), degZeroProj g (n + 2) (irrPullback g n
    x) = degZeroProj (g + 1) n x
  /-- Degree-zero projection commutes with forgetful pullback. -/
  degZeroProj_forgetPullback : ∀ g n (x : carrier g n), degZeroProj g (n + 1) (forgetPullback g n
    x) = degZeroProj g n x
  /-- Point normalization `∫_{M̄_{0, 3}} 1 = 1`. -/
  topIntegral_zero_three_one : topIntegral 0 3 1 = 1
  /-- Fundamental-class integration of `1` vanishes whenever `(g, n) ≠ (0, 3)`. -/
  topIntegral_one_of_ne : ∀ g n, ¬ (g = 0 ∧ n = 3) → topIntegral g n 1 = 0
  /-- Fundamental-class integration is invariant under marking bijections. -/
  topIntegral_reindexPullback : ∀ {g n₁ n₂} (e : Fin n₁ ≃ Fin n₂) (x : carrier g n₁), topIntegral g
    n₂ (reindexPullback e x) = topIntegral g n₁ x
  /-- Projection formula vanishing `∫_{M̄_{g, n+1}} π^*(x) = 0` in the stable range. -/
  topIntegral_forgetPullback : ∀ g n, 2 < 2 * g + n → ∀ x : carrier g n, topIntegral g (n + 1)
    (forgetPullback g n x) = 0
  /-- Keel's boundary relation on `M̄_{0, 4 + m}`. -/
  keel_genus_zero : ∀ (m : ℕ) (π₁ π₂ : Equiv.Perm (Fin 4)) (α : carrier 0 (4 + m)), (∑ S : Finset
    (Fin m), tensorBilinearLift (topIntegral 0 (2 + S.card + 1)) (topIntegral 0 (2 + Sᶜ.card + 1))
    (sepPullback 0 0 (2 + S.card) (2 + Sᶜ.card) (reindexPullback (keelSplitEquiv π₁ S).symm α))) =
    (∑ S : Finset (Fin m), tensorBilinearLift (topIntegral 0 (2 + S.card + 1)) (topIntegral 0 (2 +
    Sᶜ.card + 1)) (sepPullback 0 0 (2 + S.card) (2 + Sᶜ.card) (reindexPullback (keelSplitEquiv π₂
    S).symm α)))
  /-- Zeroth Hodge Chern class `λ_0 = 1`. -/
  hodgeLambda_zero : ∀ g n, hodgeLambda g n 0 = 1
  /-- Vanishing of `λ_k` above the rank `g` of the Hodge bundle. -/
  hodgeLambda_gt : ∀ {g n k}, g < k → hodgeLambda g n k = 0
  /-- Positive Hodge Chern classes vanish under degree-zero projection. -/
  degZeroProj_hodgeLambda_pos : ∀ {g n k}, 0 < k → degZeroProj g n (hodgeLambda g n k) = 0
  /-- Marking bijections fix `λ_k`. -/
  reindexPullback_hodgeLambda : ∀ {g n₁ n₂} (e : Fin n₁ ≃ Fin n₂) (k : ℕ), reindexPullback e
    (hodgeLambda g n₁ k) = hodgeLambda g n₂ k
  /-- Whitney sum formula `ξ_sep^*(λ_k) = ∑_{a+b=k} λ_a ⊗ λ_b` on separating nodes. -/
  sepPullback_hodgeLambda : ∀ g₁ g₂ n₁ n₂ k, sepPullback g₁ g₂ n₁ n₂ (hodgeLambda (g₁ + g₂) (n₁ +
    n₂) k) = ∑ ab ∈ antidiagonal k, (hodgeLambda g₁ (n₁ + 1) ab.1) ⊗ₜ[R] (hodgeLambda g₂ (n₂ + 1)
    ab.2)
  /-- Extension pullback formula `ξ_irr^*(λ_k) = λ_k` on non-separating nodes. -/
  irrPullback_hodgeLambda : ∀ g n k, irrPullback g n (hodgeLambda (g + 1) n k) = hodgeLambda g (n +
    2) k
  /-- Forgetful pullback formula `π^*(λ_k) = λ_k`. -/
  forgetPullback_hodgeLambda : ∀ g n k, forgetPullback g n (hodgeLambda g n k) = hodgeLambda g (n +
    1) k
attribute [instance] ModuliCurveCohomology.instCommRing ModuliCurveCohomology.instAlgebra
section HodgeModuliRealization
open MvPolynomial
/-- Splitting-principle Chern polynomial `∏_{i < g} (1 + x_i T)` over `MvPolynomial (Fin g) R`. -/
noncomputable def hodgeChernPoly (R : Type u) [CommRing R] (g : ℕ) : Polynomial (MvPolynomial (Fin
  g) R) := ∏ i : Fin g, (1 + Polynomial.C (X i) * Polynomial.X)
/-- Splitting-principle Hodge realization of `ModuliCurveCohomology R` over any `ℚ`-algebra `R`. -/
noncomputable def hodgeModuliCohomology (R : Type u) [CommRing R] [Algebra ℚ R] :
  ModuliCurveCohomology.{u, u} R where
  carrier g _ := MvPolynomial (Fin g) R
  degZeroProj _ _ := aeval 0
  topIntegral g n := if g = 0 ∧ n = 3 then (aeval 0).toLinearMap else if hg1 : g = 1 ∧ n = 1 then
      algebraMap ℚ R (1 / 24 : ℚ) • lcoeff R (Finsupp.single ⟨0, by omega⟩ 1)
    else 0
  reindexPullback _ := AlgEquiv.refl
  sepPullback g₁ g₂ _ _ := aeval fun a : Fin (g₁ + g₂) ↦ match finSumFinEquiv.symm a with
    | .inl i => (X i : MvPolynomial (Fin g₁) R) ⊗ₜ[R] 1
    | .inr j => 1 ⊗ₜ[R] (X j : MvPolynomial (Fin g₂) R)
  irrPullback g _ := aeval fun a : Fin (g + 1) ↦ Fin.lastCases 0 X a
  forgetPullback _ _ := AlgHom.id R _
  hodgeLambda g _ k := (hodgeChernPoly R g).coeff k
  reindexPullback_refl _ _ := rfl
  reindexPullback_trans _ _ _ := rfl
  degZeroProj_reindexPullback _ _ := rfl
  degZeroProj_sepPullback g₁ g₂ _ _ x := by
    let φ : (MvPolynomial (Fin g₁) R ⊗[R] MvPolynomial (Fin g₂) R) →ₐ[R] R :=
      Algebra.TensorProduct.productLeftAlgHom (aeval 0) (aeval 0)
    have hlift : tensorBilinearLift (aeval (0 : Fin g₁ → R)).toLinearMap (aeval (0 : Fin g₂ →
      R)).toLinearMap = φ.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ by simp [φ, Algebra.TensorProduct.productLeftAlgHom]
    rw [hlift]; change (φ.comp (aeval _)) x = aeval 0 x
    congr 1; apply algHom_ext; intro a; simp only [AlgHom.comp_apply, aeval_X, Pi.zero_apply]
    cases finSumFinEquiv.symm a <;> simp [φ, Algebra.TensorProduct.productLeftAlgHom]
  degZeroProj_irrPullback _ _ x := by
    change ((aeval (0 : Fin _ → R)).comp (aeval _)) x = aeval 0 x
    congr 1; apply algHom_ext; intro a; simp only [AlgHom.comp_apply, aeval_X, Pi.zero_apply]
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) a
  degZeroProj_forgetPullback _ _ _ := rfl
  topIntegral_zero_three_one := by simp
  topIntegral_one_of_ne g n hne := by
    rw [ite_eq_right hne]; split_ifs with hg1
    · rcases hg1 with ⟨rfl, rfl⟩; simp only [LinearMap.smul_apply, lcoeff_apply, smul_eq_mul]
      rw [show (1 : MvPolynomial (Fin 1) R) = C 1 from rfl, coeff_C, ite_eq_right
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm, mul_zero]
    · rfl
  topIntegral_reindexPullback e _ := by
    obtain rfl : _ = _ := Fintype.card_fin _ ▸ Fintype.card_fin _ ▸ Fintype.card_eq.mpr ⟨e⟩; rfl
  topIntegral_forgetPullback g n hstab _ := by
    rw [ite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  keel_genus_zero _ _ _ _ := rfl
  hodgeLambda_zero g _ := by
    rw [hodgeChernPoly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]; simp
  hodgeLambda_gt {g _ k} hgk := Polynomial.coeff_eq_zero_of_natDegree_lt <|
    (Polynomial.natDegree_prod_le univ _).trans_lt <| (sum_le_card_nsmul univ _ 1 fun i _ ↦
    (Polynomial.natDegree_add_le _ _).trans <| max_le (by simp) <| (Polynomial.natDegree_C_mul_le _
    _).trans Polynomial.natDegree_X_le).trans_lt (by simpa using hgk)
  degZeroProj_hodgeLambda_pos {g _ k} hk := by
    rw [← RingHom.coe_coe, ← Polynomial.coeff_map, hodgeChernPoly, Polynomial.map_prod]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.coeff_one, hk.ne']
  reindexPullback_hodgeLambda _ _ := rfl
  sepPullback_hodgeLambda g₁ g₂ _ _ k := by
    let T := MvPolynomial (Fin g₁) R ⊗[R] MvPolynomial (Fin g₂) R
    let iL := (Algebra.TensorProduct.includeLeft : MvPolynomial (Fin g₁) R →ₐ[R] T).toRingHom
    let iR := (Algebra.TensorProduct.includeRight : MvPolynomial (Fin g₂) R →ₐ[R] T).toRingHom
    let φ : MvPolynomial (Fin (g₁ + g₂)) R →ₐ[R] T := aeval fun a ↦ match finSumFinEquiv.symm a with
      | .inl i => iL (X i)
      | .inr j => iR (X j)
    change φ.toRingHom ((hodgeChernPoly R (g₁ + g₂)).coeff k) = _
    rw [← Polynomial.coeff_map, hodgeChernPoly, Polynomial.map_prod, ← finSumFinEquiv.prod_comp,
      Fintype.prod_sum_type]
    have hL : (∏ i : Fin g₁, Polynomial.map φ.toRingHom (1 + Polynomial.C (X (finSumFinEquiv (.inl
      i))) * Polynomial.X)) = Polynomial.map iL (hodgeChernPoly R g₁) := by
      rw [hodgeChernPoly, Polynomial.map_prod]
      exact prod_congr rfl fun _ _ ↦ by simp [φ, Polynomial.map_add, Polynomial.map_mul]
    have hR : (∏ j : Fin g₂, Polynomial.map φ.toRingHom (1 + Polynomial.C (X (finSumFinEquiv (.inr
      j))) * Polynomial.X)) = Polynomial.map iR (hodgeChernPoly R g₂) := by
      rw [hodgeChernPoly, Polynomial.map_prod]
      exact prod_congr rfl fun _ _ ↦ by simp [φ, Polynomial.map_add, Polynomial.map_mul]
    rw [hL, hR, Polynomial.coeff_mul]; refine sum_congr rfl fun _ _ ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    change (_ ⊗ₜ[R] (1 : MvPolynomial (Fin g₂) R)) * ((1 : MvPolynomial (Fin g₁) R) ⊗ₜ[R] _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  irrPullback_hodgeLambda g _ k := by
    rw [← RingHom.coe_coe, ← Polynomial.coeff_map, hodgeChernPoly, hodgeChernPoly,
      Polynomial.map_prod, Fin.prod_univ_castSucc]
    simp [Polynomial.map_add, Polynomial.map_mul]
  forgetPullback_hodgeLambda _ _ _ := rfl
/-- On `hodgeModuliCohomology R`, `∫_{M̄_{1, 1}} λ_1 = 1 / 24`. -/
@[simp, grind =]
theorem hodgeModuliCohomology_topIntegral_lambda_one_one (R : Type u) [CommRing R] [Algebra ℚ R] :
  (hodgeModuliCohomology R).topIntegral 1 1 ((hodgeModuliCohomology R).hodgeLambda 1 1 1) =
  algebraMap ℚ R (1 / 24 : ℚ) := by
  dsimp only [hodgeModuliCohomology, hodgeChernPoly]
  rw [ite_eq_right (by decide), dite_eq_left ⟨rfl, rfl⟩]
  simp only [Fin.prod_univ_one, Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ite_false,
    zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  change algebraMap ℚ R (1 / 24 : ℚ) * (X (0 : Fin 1) : MvPolynomial (Fin 1) R).coeff
    (Finsupp.single (0 : Fin 1) 1) = _
  rw [coeff_X_same, mul_one]
end HodgeModuliRealization

/-! ### 3. Kontsevich–Manin Cohomological Field Theories -/
/-- **Kontsevich–Manin CohFT** on `B → R` with metric `η` and flat unit `e_{b₀}` in `H`. -/
@[ext] structure CohomologicalFieldTheory {R : Type u} [CommRing R] (H : ModuliCurveCohomology.{u,
  w} R) {B : Type v} [Fintype B] [DecidableEq B] (η : Matrix B B R) (b₀ : B) where
  /-- Basis-tuple CohFT classes `Ω_{g, n}(e_{c_0}, …, e_{c_{n-1}}) ∈ H^•(M̄_{g, n}; R)`. -/
  correlator : ∀ g n, (Fin n → B) → H.carrier g n
  /-- Canonical vanishing outside the stable range `2g - 2 + n > 0`. -/
  correlator_unstable : ∀ g n, 2 * g + n ≤ 2 → ∀ c : Fin n → B, correlator g n c = 0
  /-- `S_n` and marking-bijection equivariance of `Ω_{g, n}`. -/
  reindex_equivariant : ∀ {g n₁ n₂}, 2 < 2 * g + n₁ → ∀ (e : Fin n₁ ≃ Fin n₂) (c : Fin n₂ → B),
    H.reindexPullback e.symm (correlator g n₂ c) = correlator g n₁ (c ∘ e)
  /-- Separating clutching factorization `ξ_sep^* Ω_{g₁+g₂, n₁+n₂} = ∑ η^{μν} Ω ⊗ Ω`. -/
  sep_clutch : ∀ g₁ g₂ n₁ n₂, 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ (c₁ : Fin n₁ → B)
    (c₂ : Fin n₂ → B), H.sepPullback g₁ g₂ n₁ n₂ (correlator (g₁ + g₂) (n₁ + n₂) (Fin.append c₁
    c₂)) = ∑ μ : B, ∑ ν : B, η⁻¹ μ ν • ((correlator g₁ (n₁ + 1) (Fin.snoc c₁ μ)) ⊗ₜ[R] (correlator
    g₂ (n₂ + 1) (Fin.snoc c₂ ν)))
  /-- Non-separating clutching factorization `ξ_irr^* Ω_{g+1, n} = ∑ η^{μν} Ω_{g, n+2}`. -/
  irr_clutch : ∀ g n, 2 < 2 * g + (n + 2) → ∀ c : Fin n → B, H.irrPullback g n (correlator (g + 1)
    n c) = ∑ μ : B, ∑ ν : B, η⁻¹ μ ν • correlator g (n + 2) (Fin.snoc (Fin.snoc c μ) ν)
  /-- Flat-unit forgetful pullback `Ω_{g, n+1}(v_1, …, v_n, e_{b₀}) = π^* Ω_{g, n}(v_1, …, v_n)`. -/
  flat_unit : ∀ g n, 2 < 2 * g + n → ∀ c : Fin n → B, correlator g (n + 1) (Fin.snoc c b₀) =
    H.forgetPullback g n (correlator g n c)
  /-- Genus-zero metric normalization `Ω_{0, 3}(e_{b₁}, e_{b₂}, e_{b₀}) = η_{b₁, b₂}`. -/
  zero_three_unit : ∀ b₁ b₂ : B, correlator 0 3 ![b₁, b₂, b₀] = algebraMap R (H.carrier 0 3) (η b₁
    b₂)
namespace CohomologicalFieldTheory
variable {R : Type u} [CommRing R] {H : ModuliCurveCohomology.{u, w} R} {B : Type v} [Fintype B]
  [DecidableEq B] {η : Matrix B B R} {b₀ : B}
/-- Multilinear evaluation `Ω_{g, n}(v_0, …, v_{n-1}) ∈ H^•(M̄_{g, n}; R)` of a CohFT. -/
def eval (Ω : CohomologicalFieldTheory H η b₀) (g n : ℕ) (v : Fin n → (B → R)) : H.carrier g n := ∑
  c : Fin n → B, (∏ i : Fin n, v i (c i)) • Ω.correlator g n c
/-- Evaluating `Ω.eval` on standard basis vectors `Pi.single (c i) 1` recovers `Ω.correlator`. -/
@[simp] theorem eval_single (Ω : CohomologicalFieldTheory H η b₀) (g n : ℕ) (c : Fin n → B) :
  Ω.eval g n (fun i ↦ Pi.single (c i) 1) = Ω.correlator g n c := by
  rw [eval, sum_eq_single c (fun c' _ hc' ↦ by
      have hex : ∃ i : Fin n, c' i ≠ c i := by
        by_contra hall; push Not at hall; exact hc' (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi 1), zero_smul])
    (fun hc ↦ absurd (mem_univ c) hc), prod_eq_one fun i _ ↦ Pi.single_eq_same (c i) 1, one_smul]
/-- Fundamental-class integral of `Ω_{g, n}` is invariant under marking bijections. -/
theorem topIntegral_correlator_comp_equiv (Ω : CohomologicalFieldTheory H η b₀) {g n₁ n₂ : ℕ}
  (hstab : 2 < 2 * g + n₁) (e : Fin n₁ ≃ Fin n₂) (c : Fin n₂ → B) : H.topIntegral g n₁
  (Ω.correlator g n₁ (c ∘ e)) = H.topIntegral g n₂ (Ω.correlator g n₂ c) := by
  rw [← Ω.reindex_equivariant hstab e c, H.topIntegral_reindexPullback]
/-- Degree-zero projection of `Ω_{g, n}` is invariant under marking bijections. -/
theorem degZeroProj_correlator_comp_equiv (Ω : CohomologicalFieldTheory H η b₀) {g n₁ n₂ : ℕ}
  (hstab : 2 < 2 * g + n₁) (e : Fin n₁ ≃ Fin n₂) (c : Fin n₂ → B) : H.degZeroProj g n₁
  (Ω.correlator g n₁ (c ∘ e)) = H.degZeroProj g n₂ (Ω.correlator g n₂ c) := by
  rw [← Ω.reindex_equivariant hstab e c, H.degZeroProj_reindexPullback]
/-- A CohFT is **degree-zero** (topological) when every stable class lies in `algebraMap R _`. -/
def IsDegreeZero (Ω : CohomologicalFieldTheory H η b₀) : Prop := ∀ g n, 2 < 2 * g + n → ∀ c : Fin n
  → B, Ω.correlator g n c = algebraMap R (H.carrier g n) (H.degZeroProj g n (Ω.correlator g n c))
end CohomologicalFieldTheory

/-! ### 4. Dubrovin Formal Frobenius Manifolds, Deformed Flat Connection, and WDVV Potentiality -/
section GenusZeroPrepotential
open MvPolynomial
variable {R : Type u} [CommRing R] {B : Type v}
/-- Homogeneous degree-`k` polynomial `∑_{c : Fin k → B} f(c) ∏_i X_{c_i}` in `MvPolynomial B R`. -/
noncomputable def cohftHomogPoly [Fintype B] (k : ℕ) (f : (Fin k → B) → R) : MvPolynomial B R := ∑
  c : Fin k → B, C (f c) * ∏ i : Fin k, X (c i)
private lemma prod_X_eq_monomial {k : ℕ} (c : Fin k → B) : (∏ i : Fin k, (X (c i) : MvPolynomial B
  R)) = monomial (∑ i : Fin k, Finsupp.single (c i) 1) 1 := by
  classical
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Fin.prod_univ_castSucc, ih, X, monomial_mul_monomial, mul_one, Fin.sum_univ_castSucc]
private lemma sum_finsupp_single_one [Fintype B] (a : B) :
    (∑ b : B, (Finsupp.single a 1 : B →₀ ℕ) b) = 1 := by classical simp [Finsupp.single_apply]
private lemma coeff_cohftHomogPoly_eq_zero_of_ne [Fintype B] {k : ℕ} (f : (Fin k → B) → R) {d : B
  →₀ ℕ} (hne : ∑ b : B, d b ≠ k) : (cohftHomogPoly k f).coeff d = 0 := by
  classical
  change (lcoeff R d) (cohftHomogPoly k f) = 0
  rw [cohftHomogPoly, map_sum]; refine sum_eq_zero fun c _ ↦ ?_
  rw [lcoeff_apply, prod_X_eq_monomial, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right]
  rintro rfl; apply hne
  have hs : ∀ m : ℕ, ∀ g : Fin m → B, (∑ b : B, (∑ i : Fin m, Finsupp.single (g i) 1) b) = m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ _ ihm => intro _; simp only [Fin.sum_univ_castSucc, Finsupp.add_apply,
        sum_add_distrib, ihm, sum_finsupp_single_one]
  exact hs k c
private def snocTupleEquiv (B : Type v) (m : ℕ) : (Fin m → B) × B ≃ (Fin (m + 1) → B) where
  toFun p := Fin.snoc p.1 p.2
  invFun c := (Fin.init c, c (Fin.last m))
  left_inv p := by ext <;> simp
  right_inv c := Fin.snoc_init_self c
@[simp] private lemma snocTupleEquiv_apply {m : ℕ} (p : (Fin m → B) × B) : snocTupleEquiv B m p =
  Fin.snoc p.1 p.2 := rfl
private lemma pderiv_cohftHomogPoly [Fintype B] {m : ℕ} (γ : B) (f : (Fin (m + 1) → B) → R) (hf : ∀
  (e : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1) → B), f (c ∘ e) = f c) : pderiv γ (cohftHomogPoly
  (m + 1) f) = C ((m + 1 : ℕ) : R) * cohftHomogPoly m (fun c₀ ↦ f (Fin.snoc c₀ γ)) := by
  classical
  let term : (Fin (m + 1) → B) → Fin (m + 1) → MvPolynomial B R := fun c j ↦ if c j = γ then C (f
    c) * monomial ((∑ i : Fin (m + 1), Finsupp.single (c i) 1) - Finsupp.single γ 1) 1 else 0
  have hpderiv_term : ∀ c : Fin (m + 1) → B, pderiv γ (C (f c) * ∏ i : Fin (m + 1), X (c i)) = ∑ j
    : Fin (m + 1), term c j := fun c ↦ by
    rw [pderiv_C_mul, prod_X_eq_monomial, pderiv_monomial, mul_comm (1 : R), ← C_mul_monomial]
    have hcnt : ∀ k : ℕ, ∀ g : Fin k → B, (((∑ i : Fin k, Finsupp.single (g i) 1) γ : ℕ) : R) = ∑ j
      : Fin k, if g j = γ then (1 : R) else 0 := by
      intro k; induction k with
      | zero => intro _; simp
      | succ _ ih => intro g; rw [Fin.sum_univ_castSucc, Finsupp.add_apply, Nat.cast_add, ih,
          Fin.sum_univ_castSucc, Finsupp.single_apply]; split_ifs <;> simp
    rw [hcnt (m + 1) c, map_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by dsimp only [term]; split_ifs <;> simp
  rw [cohftHomogPoly, map_sum]; simp_rw [hpderiv_term]; rw [sum_comm]
  have hj_eq : ∀ j : Fin (m + 1), (∑ c : Fin (m + 1) → B, term c j) = cohftHomogPoly m (fun c₀ ↦ f
    (Fin.snoc c₀ γ)) := fun j ↦ by
    let σ := Equiv.swap j (Fin.last m)
    let ePerm : (Fin (m + 1) → B) ≃ (Fin (m + 1) → B) := Equiv.arrowCongr σ (Equiv.refl B)
    rw [← ePerm.sum_comp]
    have hstep : ∀ c' : Fin (m + 1) → B, term (ePerm c') j = term c' (Fin.last m) := fun c' ↦ by
      dsimp only [term]
      have hjlast : ePerm c' j = c' (Fin.last m) := by simp [ePerm, σ]
      have hsum : (∑ i : Fin (m + 1), Finsupp.single (ePerm c' i) 1) = ∑ i : Fin (m + 1),
        Finsupp.single (c' i) 1 := σ.symm.sum_comp fun k ↦ Finsupp.single (c' k) 1
      rw [hjlast, hsum]; change (if _ then C (f (c' ∘ σ.symm)) * _ else 0) = _; rw [hf σ.symm c']
    simp_rw [hstep]; rw [← (snocTupleEquiv B m).sum_comp, Fintype.sum_prod_type, cohftHomogPoly]
    refine sum_congr rfl fun c₀ _ ↦ ?_
    have hb_step : ∀ b : B, term (snocTupleEquiv B m (c₀, b)) (Fin.last m) = if b = γ then C (f
      (Fin.snoc c₀ γ)) * ∏ i : Fin m, X (c₀ i) else 0 := fun b ↦ by
      dsimp only [term]; rw [snocTupleEquiv_apply, Fin.snoc_last]
      by_cases hb : b = γ
      · subst hb; rw [ite_eq_left rfl, ite_eq_left rfl, prod_X_eq_monomial]; congr 2
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      · rw [ite_eq_right hb, ite_eq_right hb]
    simp_rw [hb_step]; simp
  simp_rw [hj_eq]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, C_eq_natCast]
private def equivCastSucc {a b : ℕ} (e : Fin a ≃ Fin b) : Fin (a + 1) ≃ Fin (b + 1) where
  toFun := Fin.lastCases (Fin.last b) fun i ↦ (e i).castSucc
  invFun := Fin.lastCases (Fin.last a) fun i ↦ (e.symm i).castSucc
  left_inv := Fin.lastCases (by simp) fun _ ↦ by simp
  right_inv := Fin.lastCases (by simp) fun _ ↦ by simp
private lemma snoc_comp_equiv {α : Type*} {a b : ℕ} (e : Fin a ≃ Fin b) (c : Fin b → α) (x : α) :
  Fin.snoc (c ∘ e) x = Fin.snoc c x ∘ equivCastSucc e := by
  ext j; exact Fin.lastCases (by simp [equivCastSucc]) (fun _ ↦ by simp [equivCastSucc]) j
private noncomputable def subsetSplitTupleEquiv (B : Type v) {m : ℕ} (S : Finset (Fin m)) : (Fin m
  → B) ≃ (Fin S.card → B) × (Fin Sᶜ.card → B) where
  toFun c := (fun i ↦ c (S.equivFin.symm i), fun j ↦ c (Sᶜ.equivFin.symm j))
  invFun p k := if hk : k ∈ S then p.1 (S.equivFin ⟨k, hk⟩) else p.2 (Sᶜ.equivFin ⟨k, mem_compl.mpr
    hk⟩)
  left_inv c := by ext k; by_cases hk : k ∈ S <;> simp [hk]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [(S.equivFin.symm i).2])
    (funext fun j ↦ by simp [mem_compl.mp (Sᶜ.equivFin.symm j).2])
private lemma mul_cohftHomogPoly_subsetSplit [Fintype B] {m : ℕ} (S : Finset (Fin m)) (f₁ : (Fin
  S.card → B) → R) (f₂ : (Fin Sᶜ.card → B) → R) : cohftHomogPoly S.card f₁ * cohftHomogPoly Sᶜ.card
  f₂ = cohftHomogPoly m (fun c ↦ f₁ (fun i ↦ c (S.equivFin.symm i)) * f₂ (fun j ↦ c
  (Sᶜ.equivFin.symm j))) := by
  classical
  have hpair := (Fintype.sum_prod_type fun p : (Fin S.card → B) × (Fin Sᶜ.card → B) ↦ (C (f₁ p.1) *
    ∏ a, X (p.1 a)) * (C (f₂ p.2) * ∏ b, X (p.2 b))).symm
  rw [cohftHomogPoly, cohftHomogPoly, cohftHomogPoly, sum_mul_sum, hpair, ← (subsetSplitTupleEquiv
    B S).sum_comp]
  refine sum_congr rfl fun c _ ↦ ?_; dsimp only [subsetSplitTupleEquiv]
  have hS : (∏ i : Fin S.card, (X (c (S.equivFin.symm i)) : MvPolynomial B R)) = ∏ x ∈ S, X (c x)
    := by
    rw [← prod_attach S]; exact S.equivFin.symm.prod_comp fun x ↦ X (c x.1)
  have hSc : (∏ j : Fin Sᶜ.card, (X (c (Sᶜ.equivFin.symm j)) : MvPolynomial B R)) = ∏ x ∈ Sᶜ, X (c
    x) := by
    rw [← prod_attach Sᶜ]; exact Sᶜ.equivFin.symm.prod_comp fun x ↦ X (c x.1)
  calc (C (f₁ fun i ↦ c (S.equivFin.symm i)) * ∏ a, X (c (S.equivFin.symm a))) * (C (f₂ fun j ↦ c
         (Sᶜ.equivFin.symm j)) * ∏ b, X (c (Sᶜ.equivFin.symm b)))
      = (C (f₁ fun i ↦ c (S.equivFin.symm i)) * C (f₂ fun j ↦ c (Sᶜ.equivFin.symm j))) *
          ((∏ a, X (c (S.equivFin.symm a))) * ∏ b, X (c (Sᶜ.equivFin.symm b))) := by ring
    _ = _ := by rw [← C_mul, hS, hSc, prod_mul_prod_compl]
private def appendTwoFlipInner (k : ℕ) : Fin (k + 2) ≃ Fin (2 + k) := (finSumFinEquiv (m := k) (n
  := 2)).symm.trans <| (Equiv.sumComm (Fin k) (Fin 2)).trans (finSumFinEquiv (m := 2) (n := k))
private lemma snoc_append_two_comp_flip {α : Type*} {k : ℕ} (x y z : α) (c : Fin k → α) : Fin.snoc
  (Fin.append ![x, y] c) z ∘ equivCastSucc (appendTwoFlipInner k) = Fin.snoc (Fin.snoc (Fin.snoc c
  x) y) z := by
  rw [← snoc_comp_equiv]; congr 1; ext u
  obtain ⟨a | b, rfl⟩ := (finSumFinEquiv (m := k) (n := 2)).surjective u
  · have ha : (finSumFinEquiv (m := k) (n := 2) (Sum.inl a)) = a.castSucc.castSucc := by
      ext; simp [finSumFinEquiv_apply_left]
    simp only [Function.comp_apply, appendTwoFlipInner, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, Fin.append_right]
    rw [ha, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · fin_cases b
    · simp only [Fin.zero_eta, Function.comp_apply, appendTwoFlipInner, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
        Fin.append_left]
      have hb0 : finSumFinEquiv (m := k) (n := 2) (Sum.inr 0) = (Fin.last k).castSucc := by
        ext; simp [finSumFinEquiv_apply_right]
      rw [hb0, Fin.snoc_castSucc, Fin.snoc_last]; rfl
    · simp only [Fin.mk_one, Function.comp_apply, appendTwoFlipInner, Equiv.trans_apply,
        Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
        Fin.append_left]
      have hb1 : finSumFinEquiv (m := k) (n := 2) (Sum.inr 1) = Fin.last (k + 1) := by
        ext; simp [finSumFinEquiv_apply_right]
      rw [hb1, Fin.snoc_last]; rfl
variable [Algebra ℚ R] {H : ModuliCurveCohomology.{u, w} R} [Fintype B] [DecidableEq B] {η : Matrix
  B B R} {b₀ : B}
/-- **Kontsevich–Manin genus-zero prepotential** `Φ_Ω(t)` of a CohFT `Ω`. -/
noncomputable def cohftGenusZeroPotential (Ω : CohomologicalFieldTheory H η b₀) : MvPowerSeries B R
  := fun d ↦
  let n := ∑ b : B, d b
  if 3 ≤ n then algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (cohftHomogPoly n fun c ↦ H.topIntegral 0 n
    (Ω.correlator 0 n c)).coeff d else 0
private theorem coeff_gwThirdDeriv_cohftGenusZeroPotential (Ω : CohomologicalFieldTheory H η b₀) (α
  β γ : B) (d : B →₀ ℕ) : MvPowerSeries.coeff d (gwThirdDeriv (cohftGenusZeroPotential Ω) α β γ) =
  algebraMap ℚ R (((∑ b : B, d b).factorial : ℚ)⁻¹) * (cohftHomogPoly (∑ b : B, d b) fun c ↦
  H.topIntegral 0 ((∑ b : B, d b) + 3) (Ω.correlator 0 ((∑ b : B, d b) + 3) (Fin.snoc (Fin.snoc
  (Fin.snoc c α) β) γ))).coeff d := by
  let m := ∑ b : B, d b; let d₁ := d + Finsupp.single α 1
  let d₂ := d₁ + Finsupp.single β 1; let d₃ := d₂ + Finsupp.single γ 1
  let F₃ : (Fin (m + 3) → B) → R := fun c ↦ H.topIntegral 0 (m + 3) (Ω.correlator 0 (m + 3) c)
  let F₀ : (Fin m → B) → R := fun c ↦ F₃ (Fin.snoc (Fin.snoc (Fin.snoc c α) β) γ)
  have hd₃ : ∑ b : B, d₃ b = m + 3 := by
    simp only [d₃, d₂, d₁, m, Finsupp.add_apply, sum_add_distrib, sum_finsupp_single_one]
  rw [gwThirdDeriv_def, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv]
  have hpot : MvPowerSeries.coeff d₃ (cohftGenusZeroPotential Ω) = algebraMap ℚ R (((m +
    3).factorial : ℚ)⁻¹) * (cohftHomogPoly (m + 3) F₃).coeff d₃ := by
    change (let n := ∑ b : B, d₃ b; if 3 ≤ n then _ else 0) = _
    dsimp only; rw [hd₃, ite_eq_left (by omega)]
  change MvPowerSeries.coeff d₃ (cohftGenusZeroPotential Ω) * ((d₂ γ : R) + 1) * ((d₁ β : R) + 1) *
    ((d α : R) + 1) = _
  rw [hpot]
  have hp3 : (pderiv α (pderiv β (pderiv γ (cohftHomogPoly (m + 3) F₃)))).coeff d = (cohftHomogPoly
    (m + 3) F₃).coeff d₃ * ((d₂ γ : R) + 1) * ((d₁ β : R) + 1) * ((d α : R) + 1) := by
    rw [coeff_pderiv, coeff_pderiv, coeff_pderiv]
  have hc1 := pderiv_cohftHomogPoly γ F₃ (fun e c' ↦ Ω.topIntegral_correlator_comp_equiv (by omega)
    e c')
  have hc2 := pderiv_cohftHomogPoly β (fun c' : Fin (m + 2) → B ↦ F₃ (Fin.snoc c' γ)) (fun e c'
    ↦ by rw [snoc_comp_equiv]; exact Ω.topIntegral_correlator_comp_equiv (by omega) _ _)
  have hc3 := pderiv_cohftHomogPoly α (fun c' : Fin (m + 1) → B ↦ F₃ (Fin.snoc (Fin.snoc c' β) γ))
    (fun e c' ↦ by
      rw [snoc_comp_equiv, snoc_comp_equiv]
      exact Ω.topIntegral_correlator_comp_equiv (by omega) _ _)
  have hcalc : pderiv α (pderiv β (pderiv γ (cohftHomogPoly (m + 3) F₃))) = C (((m + 3 : ℕ) : R) *
    ((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R)) * cohftHomogPoly m F₀ := by
    rw [hc1, pderiv_C_mul, pderiv_C_mul, hc2, pderiv_C_mul, hc3]
    simp only [← mul_assoc, ← C_mul]; rfl
  have hcoeff_calc := congrArg (fun p : MvPolynomial B R ↦ p.coeff d) hcalc
  rw [coeff_C_mul] at hcoeff_calc
  have hrat : algebraMap ℚ R (((m + 3).factorial : ℚ)⁻¹) * (((m + 3 : ℕ) : R) * ((m + 2 : ℕ) : R) *
    ((m + 1 : ℕ) : R)) = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
    have hq : (((m + 3).factorial : ℚ)⁻¹) * (((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) :
      ℚ)) = (m.factorial : ℚ)⁻¹ := by
      have : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [show ((m + 3).factorial : ℚ) = ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ)
        * m.factorial by simp only [Nat.factorial_succ]; push_cast; ring]
      field_simp [show ((m + 1 : ℕ) : ℚ) ≠ 0 by positivity,
        show ((m + 2 : ℕ) : ℚ) ≠ 0 by positivity, show ((m + 3 : ℕ) : ℚ) ≠ 0 by positivity]
    have hr := congrArg (algebraMap ℚ R) hq
    rwa [map_mul, map_mul, map_mul, map_natCast, map_natCast, map_natCast] at hr
  change _ = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (cohftHomogPoly m F₀).coeff d
  linear_combination algebraMap ℚ R (((m + 3).factorial : ℚ)⁻¹) * (hcoeff_calc.symm.trans hp3).symm
    + (cohftHomogPoly m F₀).coeff d * hrat
private lemma coeff_zero_gwThirdDeriv_cohftGenusZeroPotential (Ω : CohomologicalFieldTheory H η b₀)
  (i j k : B) : MvPowerSeries.coeff 0 (gwThirdDeriv (cohftGenusZeroPotential Ω) i j k) =
  H.topIntegral 0 3 (Ω.correlator 0 3 ![i, j, k]) := by
  rw [coeff_gwThirdDeriv_cohftGenusZeroPotential]
  generalize hk : (∑ b : B, (0 : B →₀ ℕ) b) = m; obtain rfl : m = 0 := by rw [← hk]; simp
  have h0 : (univ : Finset (Fin 0 → B)) = {Fin.elim0} := by
    ext c; exact ⟨fun _ ↦ mem_singleton.mpr (Subsingleton.elim c Fin.elim0), fun _ ↦ mem_univ c⟩
  have hsnoc : Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → B) i) j) k = ![i, j, k] := by
    ext a; fin_cases a <;> rfl
  rw [cohftHomogPoly, h0, sum_singleton]; simp [hsnoc]
/-- Every CohFT genus-zero prepotential satisfies `SatisfiesFlatIdentity`. -/
theorem satisfiesFlatIdentity_cohftGenusZeroPotential (Ω : CohomologicalFieldTheory H η b₀) :
  SatisfiesFlatIdentity (cohftGenusZeroPotential Ω) η b₀ := by
  intro β γ; rw [gwThirdDeriv_rotate]; ext d
  by_cases hd0 : d = 0
  · subst hd0; rw [coeff_zero_gwThirdDeriv_cohftGenusZeroPotential]
    simp [Ω.zero_three_unit, Algebra.algebraMap_eq_smul_one, H.topIntegral_zero_three_one]
  · rw [coeff_gwThirdDeriv_cohftGenusZeroPotential, MvPowerSeries.coeff_C, ite_eq_right hd0]
    have hmpos : 0 < ∑ b : B, d b := by
      by_contra hle; have h0sum : ∑ b : B, d b = 0 := by omega
      exact hd0 (Finsupp.ext fun b ↦ Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le
        _) (mem_univ b)).trans h0sum.le))
    let m := ∑ b : B, d b
    change algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (lcoeff R d _) = 0
    have hp0 : (cohftHomogPoly m fun c ↦ H.topIntegral 0 (m + 3) (Ω.correlator 0 (m + 3) (Fin.snoc
      (Fin.snoc (Fin.snoc c β) γ) b₀))) = 0 := by
      rw [cohftHomogPoly]; refine sum_eq_zero fun c _ ↦ ?_
      rw [Ω.flat_unit 0 (m + 2) (by omega) , H.topIntegral_forgetPullback 0 (m + 2) (by omega) ,
        map_zero, zero_mul]
    rw [hp0, map_zero, mul_zero]
private lemma keel_boundary_poly_eq_wdvv_coeff (Ω : CohomologicalFieldTheory H η b₀) (v₄ : Fin 4 →
  B) (π : Equiv.Perm (Fin 4)) (d : B →₀ ℕ) :
    let m := ∑ b : B, d b
    algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (cohftHomogPoly m fun c ↦ ∑ S : Finset (Fin m),
      tensorBilinearLift (H.topIntegral 0 (2 + S.card + 1)) (H.topIntegral 0 (2 + Sᶜ.card + 1))
      (H.sepPullback 0 0 (2 + S.card) (2 + Sᶜ.card) (H.reindexPullback (keelSplitEquiv π S).symm
      (Ω.correlator 0 (4 + m) (Fin.append v₄ c))))).coeff d =
    MvPowerSeries.coeff d (∑ μ : B, ∑ ν : B, gwThirdDeriv (cohftGenusZeroPotential Ω) (v₄ (π 0))
      (v₄ (π 1)) μ * MvPowerSeries.C (η⁻¹ μ ν) * gwThirdDeriv (cohftGenusZeroPotential Ω) ν (v₄ (π
      2)) (v₄ (π 3))) := by
  intro m; let ηinv : B → B → R := fun μ ν ↦ η⁻¹ μ ν
  let termL : ∀ k : ℕ, (Fin k → B) → B → R := fun k c₁ μ ↦ H.topIntegral 0 (k + 3) (Ω.correlator 0
    (k + 3) (Fin.snoc (Fin.snoc (Fin.snoc c₁ (v₄ (π 0))) (v₄ (π 1))) μ))
  let termR : ∀ k : ℕ, (Fin k → B) → B → R := fun k c₂ ν ↦ H.topIntegral 0 (k + 3) (Ω.correlator 0
    (k + 3) (Fin.snoc (Fin.snoc (Fin.snoc c₂ (v₄ (π 2))) (v₄ (π 3))) ν))
  have hterm : ∀ (c : Fin m → B) (S : Finset (Fin m)), tensorBilinearLift (H.topIntegral 0 (2 +
    S.card + 1)) (H.topIntegral 0 (2 + Sᶜ.card + 1)) (H.sepPullback 0 0 (2 + S.card) (2 + Sᶜ.card)
    (H.reindexPullback (keelSplitEquiv π S).symm (Ω.correlator 0 (4 + m) (Fin.append v₄ c)))) = ∑ μ
    : B, ∑ ν : B, ηinv μ ν * (termL S.card (fun i ↦ c (S.equivFin.symm i)) μ * termR Sᶜ.card (fun j
    ↦ c (Sᶜ.equivFin.symm j)) ν) := fun c S ↦ by
    rw [Ω.reindex_equivariant (by omega) (keelSplitEquiv π S) (Fin.append v₄ c),
      append_comp_keelSplitEquiv, Ω.sep_clutch 0 0 (2 + S.card) (2 + Sᶜ.card) (by omega) (by omega)
      , map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_; rw [map_sum]; refine sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, tensorBilinearLift_tmul, smul_eq_mul, ← Ω.topIntegral_correlator_comp_equiv
      (by omega) (equivCastSucc (appendTwoFlipInner S.card)), ← Ω.topIntegral_correlator_comp_equiv
      (by omega) (equivCastSucc (appendTwoFlipInner Sᶜ.card)), snoc_append_two_comp_flip,
      snoc_append_two_comp_flip]
  have hpoly : (cohftHomogPoly m fun c ↦ ∑ S : Finset (Fin m), tensorBilinearLift (H.topIntegral 0
    (2 + S.card + 1)) (H.topIntegral 0 (2 + Sᶜ.card + 1)) (H.sepPullback 0 0 (2 + S.card) (2 +
    Sᶜ.card) (H.reindexPullback (keelSplitEquiv π S).symm (Ω.correlator 0 (4 + m) (Fin.append v₄
    c))))) = ∑ μ : B, ∑ ν : B, C (ηinv μ ν) * ∑ S : Finset (Fin m), cohftHomogPoly S.card (termL
    S.card · μ) * cohftHomogPoly Sᶜ.card (termR Sᶜ.card · ν) := by
    simp_rw [hterm]; rw [cohftHomogPoly]; simp_rw [map_sum, sum_mul]; rw [sum_comm]
    simp_rw [mul_sum]; rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun S _ ↦ ?_
    rw [mul_cohftHomogPoly_subsetSplit, cohftHomogPoly, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [C_mul]; ring
  change algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (lcoeff R d _) = MvPowerSeries.coeff d (∑ μ, ∑ ν, _
    * MvPowerSeries.C (ηinv μ ν) * _)
  rw [hpoly, map_sum, mul_sum, map_sum]; refine sum_congr rfl fun μ _ ↦ ?_
  rw [map_sum, mul_sum, map_sum]; refine sum_congr rfl fun ν _ ↦ ?_
  rw [lcoeff_apply, coeff_C_mul, ← lcoeff_apply, map_sum]
  let D₃ := gwThirdDeriv (cohftGenusZeroPotential Ω)
  have hrhs : MvPowerSeries.coeff d (D₃ (v₄ (π 0)) (v₄ (π 1)) μ * MvPowerSeries.C (ηinv μ ν) * D₃ ν
    (v₄ (π 2)) (v₄ (π 3))) = ηinv μ ν * ∑ d₁₂ ∈ antidiagonal d, MvPowerSeries.coeff d₁₂.1 (D₃ (v₄
    (π 0)) (v₄ (π 1)) μ) * MvPowerSeries.coeff d₁₂.2 (D₃ (v₄ (π 2)) (v₄ (π 3)) ν) := by
    dsimp only [D₃]
    rw [gwThirdDeriv_rotate (cohftGenusZeroPotential Ω) ν (v₄ (π 2)) (v₄ (π 3)), show D₃ (v₄ (π 0))
      (v₄ (π 1)) μ * MvPowerSeries.C (ηinv μ ν) * D₃ (v₄ (π 2)) (v₄ (π 3)) ν = MvPowerSeries.C
      (ηinv μ ν) * (D₃ (v₄ (π 0)) (v₄ (π 1)) μ * D₃ (v₄ (π 2)) (v₄ (π 3)) ν) by ring,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul]
  rw [hrhs, mul_left_comm (algebraMap ℚ R _)]; congr 1
  simp_rw [lcoeff_apply, coeff_mul]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun d₁₂ hd12 ↦ ?_
  set m₁ := ∑ b : B, d₁₂.1 b; set m₂ := ∑ b : B, d₁₂.2 b
  let cL₁ := (cohftHomogPoly m₁ (termL m₁ · μ)).coeff d₁₂.1
  let cR₁ := (cohftHomogPoly m₂ (termR m₂ · ν)).coeff d₁₂.2
  have hs12 : m₁ + m₂ = m := by simp [m₁, m₂, m, ← mem_antidiagonal.mp hd12, sum_add_distrib]
  have hScard : ∀ S : Finset (Fin m), (cohftHomogPoly S.card (termL S.card · μ)).coeff d₁₂.1 *
    (cohftHomogPoly Sᶜ.card (termR Sᶜ.card · ν)).coeff d₁₂.2 = if S.card = m₁ then cL₁ * cR₁ else 0
    := fun S ↦ by
    by_cases hS : S.card = m₁
    · have hSc : Sᶜ.card = m₂ := by
        have := (card_add_card_compl S).trans (Fintype.card_fin m); omega
      rw [ite_eq_left hS]; dsimp only [cL₁, cR₁]; rw [hS, hSc]
    · rw [ite_eq_right hS, coeff_cohftHomogPoly_eq_zero_of_ne _ (Ne.symm hS), zero_mul]
  simp_rw [hScard]
  rw [← sum_filter, show (univ.filter fun S : Finset (Fin m) ↦ S.card = m₁) = (univ : Finset (Fin
    m)).powersetCard m₁ by ext S; simp [mem_powersetCard], sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp only [D₃]; rw [coeff_gwThirdDeriv_cohftGenusZeroPotential,
    coeff_gwThirdDeriv_cohftGenusZeroPotential]
  have hcf : algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * ((m.choose m₁ : ℕ) : R) = algebraMap ℚ R
    ((m₁.factorial : ℚ)⁻¹) * algebraMap ℚ R ((m₂.factorial : ℚ)⁻¹) := by
    have hq : ((m.factorial : ℚ)⁻¹) * (m.choose m₁ : ℚ) = ((m₁.factorial : ℚ)⁻¹) * ((m₂.factorial :
      ℚ)⁻¹) := by
      have hqnat : (m.choose m₁ : ℚ) * m₁.factorial * m₂.factorial = m.factorial :=
        mod_cast (by rw [← hs12, add_comm m₁ m₂, mul_right_comm]
                     exact Nat.add_choose_mul_factorial_mul_factorial m₂ m₁)
      field_simp [Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero _)]
      linear_combination hqnat
    have hr := congrArg (algebraMap ℚ R) hq
    rwa [map_mul, map_mul, map_natCast] at hr
  change algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (((m.choose m₁ : ℕ) : R) * (cL₁ * cR₁)) =
    (algebraMap ℚ R ((m₁.factorial : ℚ)⁻¹) * cL₁) * (algebraMap ℚ R ((m₂.factorial : ℚ)⁻¹) * cR₁)
  linear_combination (cL₁ * cR₁) * hcf
/-- Every CohFT genus-zero prepotential `cohftGenusZeroPotential Ω` satisfies `SatisfiesWDVV`. -/
theorem satisfiesWDVV_cohftGenusZeroPotential (Ω : CohomologicalFieldTheory H η b₀) : SatisfiesWDVV
  (cohftGenusZeroPotential Ω) η := by
  intro α β γ δ; ext d
  let v₄ : Fin 4 → B := ![α, β, γ, δ]
  let π₁ : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)
  let π₂ : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  have h1 := keel_boundary_poly_eq_wdvv_coeff Ω v₄ π₁ d
  have h2 := keel_boundary_poly_eq_wdvv_coeff Ω v₄ π₂ d
  change _ = MvPowerSeries.coeff d (∑ μ, ∑ ν, gwThirdDeriv _ α β μ * _ * gwThirdDeriv _ ν γ δ) at h1
  change _ = MvPowerSeries.coeff d (∑ μ, ∑ ν, gwThirdDeriv _ β γ μ * _ * gwThirdDeriv _ ν α δ) at h2
  rw [← h1, ← h2]; congr 1; refine congrArg (fun p : MvPolynomial B R ↦ p.coeff d) ?_
  rw [cohftHomogPoly, cohftHomogPoly]; refine sum_congr rfl fun c _ ↦ ?_
  rw [H.keel_genus_zero (∑ b : B, d b) π₁ π₂ (Ω.correlator 0 (4 + ∑ b : B, d b) (Fin.append v₄ c))]
end GenusZeroPrepotential
section DubrovinConnectionAndPotentiality
open _root_.MvPowerSeries PaperLib.MvPowerSeries
/-- A **formal Dubrovin Frobenius manifold** over a commutative ring `R` on a finite basis `B`. -/
@[ext] structure DubrovinFrobeniusManifold (R : Type u) [CommRing R] (B : Type v) [Fintype B]
  [DecidableEq B] where
  /-- Constant flat Poincaré pairing matrix `η_{ij}`. -/
  metric : Matrix B B R
  /-- Distinguished coordinate index `b₀` of the flat identity field `∂_{b₀}`. -/
  unitIdx : B
  /-- Formal genus-zero prepotential `Φ(t) ∈ R⟦t^B⟧`. -/
  potential : MvPowerSeries B R
  /-- Symmetry and invertibility of `metric`. -/
  isPoincare : IsPoincareMetric metric
  /-- Flat-identity equation `∂_{unitIdx} ∂_j ∂_k Φ = η_{jk}`. -/
  flatIdentity : SatisfiesFlatIdentity potential metric unitIdx
  /-- WDVV associativity system on `potential` with respect to `metric`. -/
  wdvv : SatisfiesWDVV potential metric
/-- Canonical formal `DubrovinFrobeniusManifold` induced by any `CohomologicalFieldTheory`. -/
noncomputable def cohftFrobeniusManifold {R : Type u} [CommRing R] [Algebra ℚ R] {H :
  ModuliCurveCohomology.{u, w} R} {B : Type v} [Fintype B] [DecidableEq B] {η : Matrix B B R} {b₀ :
  B} (hη : IsPoincareMetric η) (Ω : CohomologicalFieldTheory H η b₀) : DubrovinFrobeniusManifold R
  B where
  metric := η
  unitIdx := b₀
  potential := cohftGenusZeroPotential Ω
  isPoincare := hη
  flatIdentity := satisfiesFlatIdentity_cohftGenusZeroPotential Ω
  wdvv := satisfiesWDVV_cohftGenusZeroPotential Ω
variable {R : Type u} [CommRing R] {B : Type v} [Fintype B]
/-- **Dubrovin deformed flat-pencil connection** `∇^{Dub, z}_X Y = ∇^{LC}_X Y + z⁻¹ X ⋆_c Y`. -/
noncomputable def dubrovinConnection [DecidableEq B] (η : Matrix B B R) (c : B → B → B →
  MvPowerSeries B R) (z : Rˣ) (X Y : B → MvPowerSeries B R) : B → MvPowerSeries B R := fun m ↦ (∑ i
  : B, X i * pderiv i (Y m)) + C ((z⁻¹ : Rˣ) : R) * ∑ i : B, ∑ j : B, X i * Y j * ∑ k : B, c i j k
  * C (η⁻¹ k m)
/-- Torsion tensor `T^{Dub, z}(∂_α, ∂_β) = ∇^{Dub, z}_{∂_α} ∂_β - ∇^{Dub, z}_{∂_β} ∂_α`. -/
noncomputable def dubrovinTorsion [DecidableEq B] (η : Matrix B B R) (c : B → B → B → MvPowerSeries
  B R) (z : Rˣ) (α β : B) : B → MvPowerSeries B R := dubrovinConnection η c z (Pi.single α 1)
  (Pi.single β 1) - dubrovinConnection η c z (Pi.single β 1) (Pi.single α 1)
/-- Curvature tensor `R^{Dub, z}(∂_α, ∂_β) ∂_γ = [∇^{Dub, z}_{∂_α}, ∇^{Dub, z}_{∂_β}] ∂_γ`. -/
noncomputable def dubrovinCurvature [DecidableEq B] (η : Matrix B B R) (c : B → B → B →
  MvPowerSeries B R) (z : Rˣ) (α β γ : B) : B → MvPowerSeries B R := dubrovinConnection η c z
  (Pi.single α 1) (dubrovinConnection η c z (Pi.single β 1) (Pi.single γ 1)) - dubrovinConnection η
  c z (Pi.single β 1) (dubrovinConnection η c z (Pi.single α 1) (Pi.single γ 1))
/-- Quadratic associator tensor governing the `z⁻²` coefficient of `dubrovinCurvature`. -/
noncomputable def dubrovinQuad [DecidableEq B] (η : Matrix B B R) (c : B → B → B → MvPowerSeries B
  R) (α β γ δ : B) : MvPowerSeries B R := ∑ j : B, ((∑ k : B, c β γ k * C (η⁻¹ k j)) * (∑ k : B, c
  α j k * C (η⁻¹ k δ)) - (∑ k : B, c α γ k * C (η⁻¹ k j)) * (∑ k : B, c β j k * C (η⁻¹ k δ)))
private lemma dubrovinConnection_single_single [DecidableEq B] (η : Matrix B B R) (c : B → B → B →
  MvPowerSeries B R) (z : Rˣ) (β γ m : B) : dubrovinConnection η c z (Pi.single β 1) (Pi.single γ
  1) m = C ((z⁻¹ : Rˣ) : R) * ∑ k : B, c β γ k * C (η⁻¹ k m) := by
  have hp0 : ∀ i : B, pderiv i ((Pi.single γ (1 : MvPowerSeries B R) : B → MvPowerSeries B R) m) =
    0 := fun i ↦ by
    by_cases h : m = γ
    · subst h; rw [Pi.single_eq_same, pderiv_one]
    · rw [Pi.single_eq_of_ne h, map_zero]
  simp only [dubrovinConnection, hp0, mul_zero, sum_const_zero, zero_add]; congr 1
  rw [sum_eq_single β (fun _ _ hi ↦ sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hi]) (fun h ↦
    absurd (mem_univ β) h), sum_eq_single γ (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦
    absurd (mem_univ γ) h)]; simp
omit [Fintype B] in private lemma pderiv_C_mul_series (α : B) (r : R) (f : MvPowerSeries B R) :
  pderiv α (C r * f) = C r * pderiv α f := by
  rw [Derivation.leibniz]; simp [pderiv_C, smul_eq_mul]
/-- Explicit spectral expansion of `dubrovinCurvature η c z α β γ δ` in `z⁻¹` and `z⁻²`. -/
theorem dubrovinCurvature_apply [DecidableEq B] (η : Matrix B B R) (c : B → B → B → MvPowerSeries B
  R) (z : Rˣ) (α β γ δ : B) : dubrovinCurvature η c z α β γ δ = C ((z⁻¹ : Rˣ) : R) * (pderiv α (∑ k
  : B, c β γ k * C (η⁻¹ k δ)) - pderiv β (∑ k : B, c α γ k * C (η⁻¹ k δ))) + C (((z⁻¹ : Rˣ) : R) ^
  2) * dubrovinQuad η c α β γ δ := by
  have hexp : ∀ u v : B, dubrovinConnection η c z (Pi.single u 1) (dubrovinConnection η c z
    (Pi.single v 1) (Pi.single γ 1)) δ = C ((z⁻¹ : Rˣ) : R) * pderiv u (∑ k : B, c v γ k * C (η⁻¹ k
    δ)) + C (((z⁻¹ : Rˣ) : R) ^ 2) * ∑ j : B, (∑ k : B, c v γ k * C (η⁻¹ k j)) * (∑ k : B, c u j k
    * C (η⁻¹ k δ)) := fun u v ↦ by
    rw [funext (dubrovinConnection_single_single η c z v γ)]; dsimp only [dubrovinConnection]
    rw [sum_eq_single u (fun _ _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (fun h ↦ absurd (mem_univ u)
      h), sum_eq_single u (fun _ _ hi ↦ sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hi]) (fun
      h ↦ absurd (mem_univ u) h)]
    simp only [Pi.single_eq_same, one_mul, pderiv_C_mul_series, map_pow]
    congr 1; rw [sq, mul_assoc]; congr 1; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  change dubrovinConnection η c z (Pi.single α 1) _ δ - dubrovinConnection η c z (Pi.single β 1) _
    δ = _
  rw [hexp α β, hexp β α, dubrovinQuad, sum_sub_distrib]; ring
/-- Formal Poincaré prepotential operator integrating a symmetric closed 3-tensor field `c`. -/
noncomputable def formalPrepotentialOfTensor [Algebra ℚ R] (c : B → B → B → MvPowerSeries B R) :
  MvPowerSeries B R :=
  let Ψ : MvPowerSeries B R := ∑ i : B, X i * ∑ j : B, X j * ∑ k : B, X k * c i j k
  fun d ↦
    let D := ∑ b : B, d b
    if 3 ≤ D then algebraMap ℚ R (((D : ℚ) * (D - 1 : ℕ) * (D - 2 : ℕ))⁻¹) * coeff d Ψ else 0
private lemma coeff_pderiv_sum_X_mul_closed (g : B → MvPowerSeries B R) (hclosed : ∀ a i : B,
  pderiv a (g i) = pderiv i (g a)) (a : B) (m : B →₀ ℕ) : coeff m (pderiv a (∑ i : B, X i * g i)) =
  (((∑ b : B, m b + 1 : ℕ) : R)) * coeff m (g a) := by
  classical
  have hl : ∀ i : B, pderiv a (X i * g i) = (if a = i then g i else 0) + X i * pderiv i (g a) :=
    fun i ↦ by
    rw [Derivation.leibniz]
    simp only [pderiv_X, Pi.single_apply, smul_eq_mul, hclosed a i, @eq_comm _ i a]
    split_ifs <;> ring
  have hterm : ∀ i : B, coeff m (X i * pderiv i (g a)) = ((m i : ℕ) : R) * coeff m (g a) := fun i
    ↦ by
      rw [X_def, coeff_monomial_mul]
      by_cases hi : Finsupp.single i 1 ≤ m
      · let n : B →₀ ℕ := m - Finsupp.single i 1
        have hsub : n + Finsupp.single i 1 = m := Finsupp.ext fun b ↦ by
          by_cases hb : b = i; · subst hb; have := hi b; simp [n] at this ⊢; omega
          · simp [n, hb]
        have hnat : n i + 1 = m i := by have := hi i; simp [n] at this ⊢; omega
        rw [ite_eq_left hi, one_mul, coeff_pderiv, hsub, show (n i : R) + 1 = ((m i : ℕ) : R) by rw
          [← hnat, Nat.cast_add, Nat.cast_one], mul_comm]
      · have hm0 : m i = 0 := by
          by_contra hne; exact hi fun b ↦ by
            by_cases hb : b = i; · subst hb; simp; omega
            · simp [hb]
        rw [ite_eq_right hi, hm0, Nat.cast_zero, zero_mul]
  rw [map_sum, map_sum]; simp_rw [hl, map_add, hterm]; rw [sum_add_distrib]
  have ha_sum : (∑ i : B, coeff m (if a = i then g i else 0)) = coeff m (g a) := by
    rw [sum_eq_single a (fun _ _ hi ↦ by rw [ite_eq_right hi.symm, map_zero]) (fun h ↦ absurd
      (mem_univ a) h), ite_eq_left rfl]
  rw [ha_sum, ← sum_mul, ← Nat.cast_sum, Nat.cast_add, Nat.cast_one]; ring
private lemma gwThirdDeriv_formalPrepotentialOfTensor [Algebra ℚ R] (c : B → B → B → MvPowerSeries
  B R) (hsym1 : ∀ i j k : B, c i j k = c j i k) (hsym2 : ∀ i j k : B, c i j k = c i k j) (hclosed :
  ∀ u i j k : B, pderiv u (c i j k) = pderiv i (c u j k)) (α β γ : B) : gwThirdDeriv
  (formalPrepotentialOfTensor c) α β γ = c α β γ := by
  classical
  let G₂ : B → B → MvPowerSeries B R := fun i j ↦ ∑ k : B, X k * c i j k
  let G₁ : B → MvPowerSeries B R := fun i ↦ ∑ j : B, X j * G₂ i j
  let Ψ : MvPowerSeries B R := ∑ i : B, X i * G₁ i
  have hG₂_c : ∀ u i j m, coeff m (pderiv u (G₂ i j)) = ((∑ b : B, m b + 1 : ℕ) : R) * coeff m (c i
    j u) := fun u i j m ↦ coeff_pderiv_sum_X_mul_closed (fun k ↦ c i j k) (fun a k ↦ by
      rw [hsym2 i j k, hsym1 i k j, hclosed a k i j, hsym1 a i j, hsym2 i a j]) u m
  have hG₁_c : ∀ u i m, coeff m (pderiv u (G₁ i)) = ((∑ b : B, m b + 1 : ℕ) : R) * coeff m (G₂ i u)
    := fun u i m ↦ coeff_pderiv_sum_X_mul_closed (fun j ↦ G₂ i j)
    (fun a j ↦ by ext n; rw [hG₂_c, hG₂_c, hsym2 i j a]) u m
  have hΨ_c : ∀ m, coeff m (pderiv γ Ψ) = ((∑ b : B, m b + 1 : ℕ) : R) * coeff m (G₁ γ) := fun m ↦
    coeff_pderiv_sum_X_mul_closed G₁ (fun a i ↦ by
      ext n; rw [hG₁_c, hG₁_c]; congr 2; exact sum_congr rfl fun k _ ↦ by rw [hsym1 i a k]) γ m
  ext m; let M := ∑ b : B, m b; let d₁ := m + Finsupp.single α 1
  let d₂ := d₁ + Finsupp.single β 1; let d₃ := d₂ + Finsupp.single γ 1
  have hd₁ : ∑ b : B, d₁ b = M + 1 := by
    simp only [d₁, M, Finsupp.add_apply, sum_add_distrib, sum_finsupp_single_one]
  have hd₂ : ∑ b : B, d₂ b = M + 2 := by
    simp only [d₂, hd₁, Finsupp.add_apply, sum_add_distrib, sum_finsupp_single_one]
  have hd₃ : ∑ b : B, d₃ b = M + 3 := by
    simp only [d₃, hd₂, Finsupp.add_apply, sum_add_distrib, sum_finsupp_single_one]
  have hcΨ : coeff m (gwThirdDeriv Ψ α β γ) = (((M + 3 : ℕ) : R) * ((M + 2 : ℕ) : R) * ((M + 1 : ℕ)
    : R)) * coeff m (c α β γ) := by
    have hs₁ : (((M + 2 + 1 : ℕ) : R) * coeff d₂ (G₁ γ)) * ((d₁ β : R) + 1) =
        ((M + 3 : ℕ) : R) * coeff d₁ (pderiv β (G₁ γ)) := by rw [coeff_pderiv]; dsimp [d₂]; ring
    have hs₂ : ((M + 3 : ℕ) : R) * (((M + 1 + 1 : ℕ) : R) * coeff d₁ (G₂ γ β)) * ((m α : R) + 1) =
        ((M + 3 : ℕ) : R) * ((M + 2 : ℕ) : R) * coeff m (pderiv α (G₂ γ β)) := by
      rw [coeff_pderiv]; dsimp [d₁]; ring
    have hs₃ : c γ β α = c α β γ := by rw [hsym1 γ β α, hsym2 β γ α, hsym1 β α γ]
    rw [gwThirdDeriv_def, coeff_pderiv, coeff_pderiv, hΨ_c d₂, hd₂, hs₁, hG₁_c β γ d₁, hd₁, hs₂,
      hG₂_c α γ β m, show ∑ b : B, m b = M from rfl, hs₃]; ring
  have hsc : coeff m (gwThirdDeriv (formalPrepotentialOfTensor c) α β γ) = algebraMap ℚ R (((M + 3
    : ℚ) * (M + 2 : ℕ) * (M + 1 : ℕ))⁻¹) * coeff m (gwThirdDeriv Ψ α β γ) := by
    rw [gwThirdDeriv_def, coeff_pderiv, coeff_pderiv, coeff_pderiv, gwThirdDeriv_def, coeff_pderiv,
      coeff_pderiv, coeff_pderiv]
    have hfp : coeff d₃ (formalPrepotentialOfTensor c) = algebraMap ℚ R (((M + 3 : ℚ) * (M + 2 : ℕ)
      * (M + 1 : ℕ))⁻¹) * coeff d₃ Ψ := by
      change (let D := ∑ b : B, d₃ b; if 3 ≤ D then _ else 0) = _
      dsimp only; rw [hd₃, ite_eq_left (by omega)]; congr 3; push_cast; ring
    change coeff d₃ (formalPrepotentialOfTensor c) * _ * _ * _ = _ * (coeff d₃ Ψ * _ * _ * _)
    rw [hfp]; ring
  have hcan : algebraMap ℚ R (((M + 3 : ℚ) * (M + 2 : ℕ) * (M + 1 : ℕ))⁻¹) * (((M + 3 : ℕ) : R) *
    ((M + 2 : ℕ) : R) * ((M + 1 : ℕ) : R)) = 1 := by
    have hq : (((M + 3 : ℚ) * (M + 2 : ℕ) * (M + 1 : ℕ))⁻¹) * (((M + 3 : ℕ) : ℚ) * ((M + 2 : ℕ) :
      ℚ) * ((M + 1 : ℕ) : ℚ)) = 1 := by
      rw [show (M + 3 : ℚ) = ((M + 3 : ℕ) : ℚ) by push_cast; ring]
      exact inv_mul_cancel₀ (by positivity)
    have hr := congrArg (algebraMap ℚ R) hq
    rwa [map_mul, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_one] at hr
  rw [hsc, hcΨ, ← mul_assoc, hcan, one_mul]
private lemma wdvv_iff_dubrovinQuad [DecidableEq B] (Φ : MvPowerSeries B R) {η : Matrix B B R} (hη
  : IsPoincareMetric η) : SatisfiesWDVV Φ η ↔ ∀ α β γ δ : B, dubrovinQuad η (gwThirdDeriv Φ) α β γ
  δ = 0 := by
  rw [← quantumMul_assoc_iff_satisfiesWDVV Φ hη, quantumMul_assoc_iff_single]
  have hsingle : ∀ a b c' δ : B, quantumMul Φ η (Pi.single a 1) (quantumMul Φ η (Pi.single b 1)
    (Pi.single c' 1)) δ = ∑ j : B, (∑ k : B, gwThirdDeriv Φ b c' k * C (η⁻¹ k j)) * (∑ k : B,
    gwThirdDeriv Φ a j k * C (η⁻¹ k δ)) := fun a b c' δ ↦ by
    rw [quantumMul_single_single, quantumMul_apply, sum_eq_single a
      (fun _ _ hi ↦ sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hi]) (fun h ↦ absurd
      (mem_univ a) h)]; simp [gwStructureConst_def]
  constructor
  · intro hassoc α β γ δ; rw [dubrovinQuad, sum_sub_distrib, sub_eq_zero]
    rw [← hsingle α β γ δ, ← hsingle β α γ δ, ← hassoc, quantumMul_comm Φ η (Pi.single α 1)
      (Pi.single β 1), hassoc]
  · intro hquad i j k; refine funext fun δ ↦ ?_
    rw [quantumMul_comm Φ η (quantumMul Φ η (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1),
      hsingle k i j δ, hsingle i j k δ]
    have hq := hquad k i j δ; rw [dubrovinQuad, sum_sub_distrib, sub_eq_zero] at hq
    simpa [gwThirdDeriv_comm_left Φ j k] using hq
/-- **Genus-0 CohFT, WDVV, and Dubrovin Flatness Equivalence** for `dubrovinConnection`. -/
theorem cohft_wdvv_dubrovin_flatness [Algebra ℚ R] {H : ModuliCurveCohomology.{u, w} R}
  [DecidableEq B] {η : Matrix B B R} {b₀ : B} (hη : IsPoincareMetric η) (Ω :
  CohomologicalFieldTheory H η b₀) (c : B → B → B → MvPowerSeries B R) (hsym1 : ∀ i j k : B, c i j
  k = c j i k) (hsym2 : ∀ i j k : B, c i j k = c i k j) : (SatisfiesFlatIdentity
  (cohftGenusZeroPotential Ω) η b₀ ∧ SatisfiesWDVV (cohftGenusZeroPotential Ω) η) ∧ ((∀ z : Rˣ, (∀
  α β : B, dubrovinTorsion η c z α β = 0) ∧ (∀ α β γ : B, dubrovinCurvature η c z α β γ = 0)) ↔ ∃ Φ
  : MvPowerSeries B R, SatisfiesWDVV Φ η ∧ ∀ i j k : B, c i j k = gwThirdDeriv Φ i j k) := by
  let ηinv : B → B → R := fun k δ ↦ η⁻¹ k δ
  refine ⟨⟨satisfiesFlatIdentity_cohftGenusZeroPotential Ω, satisfiesWDVV_cohftGenusZeroPotential
    Ω⟩, ⟨?_, ?_⟩⟩
  · intro hflat
    have hPQ : ∀ α β γ δ : B, pderiv α (∑ k : B, c β γ k * C (ηinv k δ)) = pderiv β (∑ k : B, c α γ
      k * C (ηinv k δ)) ∧ dubrovinQuad η c α β γ δ = 0 := fun α β γ δ ↦ by
      have e1 := congrFun ((hflat 1).2 α β γ) δ; have em1 := congrFun ((hflat (-1)).2 α β γ) δ
      rw [Pi.zero_apply, dubrovinCurvature_apply] at e1 em1
      simp only [inv_one, Units.val_one, one_pow, map_one, one_mul] at e1
      rw [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_sq, map_neg, map_one,
        neg_one_mul, one_mul] at em1
      set P := pderiv α (∑ k : B, c β γ k * C (ηinv k δ)) - pderiv β (∑ k : B, c α γ k * C (ηinv k
        δ))
      set Q := dubrovinQuad η c α β γ δ
      change P + Q = 0 at e1; change -P + Q = 0 at em1
      have h2P : (C (algebraMap ℚ R 2) : MvPowerSeries B R) * P = 0 := by
        have h2 : (algebraMap ℚ R 2 : R) = 1 + 1 := by
          simpa using congrArg (algebraMap ℚ R) (by norm_num : (2 : ℚ) = 1 + 1)
        rw [h2, map_add, map_one]; linear_combination e1 - em1
      have hhalf : (C (algebraMap ℚ R (1 / 2 : ℚ)) : MvPowerSeries B R) *
          C (algebraMap ℚ R 2) = 1 := by rw [← map_mul, ← map_mul]; norm_num
      have hP : P = 0 := by
        have hm := congrArg ((C (algebraMap ℚ R (1 / 2 : ℚ)) : MvPowerSeries B R) * ·) h2P
        rwa [mul_zero, ← mul_assoc, hhalf, one_mul] at hm
      exact ⟨sub_eq_zero.mp hP, by linear_combination e1 - hP⟩
    have hclosed : ∀ u i j m : B, pderiv u (c i j m) = pderiv i (c u j m) := fun u i j m ↦ by
      have hcon : ∀ v a : B, (∑ δ : B, pderiv v (∑ k : B, c a j k * C (ηinv k δ)) * C (η δ m)) =
        pderiv v (c a j m) := fun v a ↦ by
        have hpC : ∀ (f : MvPowerSeries B R) (r : R), pderiv v (f * C r) = pderiv v f * C r :=
          fun f r ↦ by rw [mul_comm f, pderiv_C_mul_series v r f, mul_comm]
        simp_rw [map_sum, hpC, sum_mul]; rw [sum_comm]
        calc ∑ k : B, ∑ δ : B, pderiv v (c a j k) * C (ηinv k δ) * C (η δ m)
            = ∑ k : B, pderiv v (c a j k) * C ((η⁻¹ * η) k m) := sum_congr rfl fun _ _ ↦ by
                simp_rw [mul_assoc, ← mul_sum]; congr 1; rw [Matrix.mul_apply, map_sum]
                exact sum_congr rfl fun _ _ ↦ (map_mul _ _ _).symm
          _ = pderiv v (c a j m) := by
                rw [hη.nonsing_inv_mul, sum_eq_single m
                  (fun _ _ hkm ↦ by simp [Matrix.one_apply_ne hkm]) (fun h ↦ absurd (mem_univ m)
                  h)]; simp
      rw [← hcon u i, ← hcon i u]; exact sum_congr rfl fun δ _ ↦ by rw [(hPQ u i j δ).1]
    let Φ := formalPrepotentialOfTensor c
    have hcΦ : ∀ i j k : B, c i j k = gwThirdDeriv Φ i j k := fun i j k ↦
      (gwThirdDeriv_formalPrepotentialOfTensor c hsym1 hsym2 hclosed i j k).symm
    refine ⟨Φ, (wdvv_iff_dubrovinQuad Φ hη).mpr fun α β γ δ ↦ ?_, hcΦ⟩
    rw [show gwThirdDeriv Φ = c from funext fun i ↦ funext fun j ↦ funext fun k ↦ (hcΦ i j k).symm]
    exact (hPQ α β γ δ).2
  · rintro ⟨Φ, hwdvv, hcΦ⟩ z
    refine ⟨fun α β ↦ funext fun m ↦ ?_, fun α β γ ↦ funext fun δ ↦ ?_⟩
    · simp only [dubrovinTorsion, Pi.sub_apply, Pi.zero_apply, dubrovinConnection_single_single,
        sub_eq_zero]
      congr 1; exact sum_congr rfl fun k _ ↦ by rw [hsym1 α β k]
    · rw [Pi.zero_apply, dubrovinCurvature_apply]
      have h1 : pderiv α (∑ k : B, c β γ k * C (ηinv k δ)) = pderiv β (∑ k : B, c α γ k * C (ηinv k
        δ)) := by
        simp_rw [map_sum]; refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm (c β γ k), mul_comm (c α γ k), pderiv_C_mul_series, pderiv_C_mul_series, hcΦ β
          γ k, hcΦ α γ k, gwThirdDeriv_def, gwThirdDeriv_def, pderiv_comm α β]
      have h2 : dubrovinQuad η c α β γ δ = 0 := by
        rw [show c = gwThirdDeriv Φ from funext fun i ↦ funext fun j ↦ funext fun k ↦ hcΦ i j k]
        exact (wdvv_iff_dubrovinQuad Φ hη).mp hwdvv α β γ δ
      change _ * (pderiv α (∑ k, c β γ k * C (ηinv k δ)) - _) + _ * dubrovinQuad η c α β γ δ = 0
      rw [h1, sub_self, mul_zero, h2, mul_zero, zero_add]
/-- **Sharpness Witness**: `nonAssocPrepotential` on `Fin 2` has nonzero Dubrovin curvature. -/
theorem not_dubrovinFlat_nonAssocPrepotential : ¬ (∀ α β γ : Fin 2, dubrovinCurvature (1 : Matrix
  (Fin 2) (Fin 2) ℚ) (gwThirdDeriv nonAssocPrepotential) 1 α β γ = 0) := by
  intro hcurv; let η : Matrix (Fin 2) (Fin 2) ℚ := 1; let Φ := nonAssocPrepotential
  refine not_satisfiesWDVV_nonAssocPrepotential ((wdvv_iff_dubrovinQuad Φ isPoincareMetric_one).mpr
    fun α β γ δ ↦ ?_)
  have hc0 := congrFun (hcurv α β γ) δ
  rw [Pi.zero_apply, dubrovinCurvature_apply, show (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = 1 from rfl, one_pow,
    map_one, one_mul, one_mul] at hc0
  have hp0 : pderiv α (∑ k, gwThirdDeriv Φ β γ k * C (η⁻¹ k δ)) = pderiv β (∑ k, gwThirdDeriv Φ α γ
    k * C (η⁻¹ k δ)) := by
    simp_rw [map_sum]; refine sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm _ (C _), mul_comm _ (C _), pderiv_C_mul_series, pderiv_C_mul_series]
    congr 1; exact pderiv_comm α β _
  change (pderiv α (∑ k, gwThirdDeriv Φ β γ k * C (η⁻¹ k δ)) - _) + dubrovinQuad η (gwThirdDeriv Φ)
    α β γ δ = 0 at hc0
  rwa [hp0, sub_self, zero_add] at hc0
end DubrovinConnectionAndPotentiality

/-! ### 5. Degree-Zero CohFTs, 2D Topological Quantum Field Theories, and Semisimple Idempotents -/
section DegreeZeroTQFT
variable {R : Type u} [CommRing R] {B : Type v} [Fintype B]
/-- Scalar `R`-bilinear pairing `⟨u, v⟩_η = ∑_{i, j} η_{ij} u_i v_j` on `B → R`. -/
def frobPairing (η : Matrix B B R) : (B → R) →ₗ[R] (B → R) →ₗ[R] R := LinearMap.mk₂ R (fun u v ↦ ∑
  i : B, ∑ j : B, η i j * u i * v j)
  (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]) (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
/-- Coordinate expansion of `frobPairing η u v`. -/
@[grind =] theorem frobPairing_apply (η : Matrix B B R) (u v : B → R) : frobPairing η u v = ∑ i :
  B, ∑ j : B, η i j * u i * v j := rfl
/-- Evaluating `frobPairing η` on standard basis vectors recovers `η i j`. -/
@[simp, grind =] theorem frobPairing_single_single [DecidableEq B] (η : Matrix B B R) (i j : B) :
  frobPairing η (Pi.single i 1) (Pi.single j 1) = η i j := by
  rw [frobPairing_apply, sum_eq_single i
    (fun _ _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne ha]) (fun h ↦ absurd (mem_univ
    i) h), sum_eq_single j (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (fun h ↦ absurd (mem_univ
    j) h)]; simp
private lemma sum_eta_mul_inv [DecidableEq B] {η : Matrix B B R} (hη : IsPoincareMetric η) (x : B →
  R) (m : B) : (∑ k : B, x k * ∑ p : B, η k p * η⁻¹ p m) = x m := by
  change (∑ k : B, x k * ((η * η⁻¹) k m)) = x m
  rw [hη.mul_nonsing_inv, sum_eq_single m (fun _ _ hkm ↦ by simp [Matrix.one_apply_ne hkm]) (fun h
    ↦ absurd (mem_univ m) h)]; simp
private lemma frobPairing_single_right [DecidableEq B] (η : Matrix B B R) (u : B → R) (μ : B) :
  frobPairing η u (Pi.single μ 1) = ∑ i : B, η i μ * u i := by
  rw [frobPairing_apply]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_eq_single μ (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ absurd (mem_univ μ)
    h)]; simp
private lemma sum_inv_mul_frobPairing_single [DecidableEq B] {η : Matrix B B R} (hη :
  IsPoincareMetric η) (v : B → R) (μ : B) : (∑ ν : B, η⁻¹ μ ν * frobPairing η v (Pi.single ν 1)) =
  v μ := by
  let ηinv : B → B → R := fun a b ↦ η⁻¹ a b
  change (∑ ν : B, ηinv μ ν * _) = v μ
  simp_rw [frobPairing_single_right, mul_sum]; rw [sum_comm]
  calc ∑ j : B, ∑ ν : B, ηinv μ ν * (η j ν * v j)
      = ∑ j : B, v j * ∑ ν : B, η j ν * η⁻¹ ν μ := sum_congr rfl fun j _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun ν _ ↦ by
          dsimp only [ηinv]; rw [hη.isSymm_inv.apply μ ν]; ring
    _ = v μ := sum_eta_mul_inv hη v μ
private lemma casimir_frobPairing [DecidableEq B] {η : Matrix B B R} (hη : IsPoincareMetric η) (u v
  : B → R) : (∑ μ : B, ∑ ν : B, η⁻¹ μ ν * frobPairing η u (Pi.single μ 1) * frobPairing η v
  (Pi.single ν 1)) = frobPairing η u v := by
  calc (∑ μ : B, ∑ ν : B, η⁻¹ μ ν * frobPairing η u (Pi.single μ 1) * frobPairing η v (Pi.single ν
         1))
      = ∑ μ : B, frobPairing η u (Pi.single μ 1) * ∑ ν : B, η⁻¹ μ ν * frobPairing η v (Pi.single ν
        1) :=
        sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ μ : B, frobPairing η u (Pi.single μ 1) * v μ :=
        sum_congr rfl fun μ _ ↦ by rw [sum_inv_mul_frobPairing_single hη v μ]
    _ = frobPairing η u v := by
        simp_rw [frobPairing_single_right, sum_mul]; rw [sum_comm, frobPairing_apply]
end DegreeZeroTQFT
/-- **Commutative Frobenius algebra** on `B → R` with unit `e_{b₀}` and pairing `frobPairing η`. -/
@[ext] structure CommutativeFrobeniusAlgebra (R : Type u) [CommRing R] (B : Type v) [Fintype B]
  [DecidableEq B] (η : Matrix B B R) (b₀ : B) where
  /-- `R`-bilinear multiplication `(B → R) →ₗ[R] (B → R) →ₗ[R] (B → R)`. -/
  mul : (B → R) →ₗ[R] (B → R) →ₗ[R] (B → R)
  /-- Commutativity `u ⋆ v = v ⋆ u`. -/
  mul_comm : ∀ u v : B → R, mul u v = mul v u
  /-- Associativity `(u ⋆ v) ⋆ w = u ⋆ (v ⋆ w)`. -/
  mul_assoc : ∀ u v w : B → R, mul (mul u v) w = mul u (mul v w)
  /-- Left unitality `e_{b₀} ⋆ u = u`. -/
  one_mul : ∀ u : B → R, mul (Pi.single b₀ 1) u = u
  /-- Frobenius invariance `⟨u ⋆ v, w⟩_η = ⟨u, v ⋆ w⟩_η`. -/
  frobenius_invariant : ∀ u v w : B → R, frobPairing η (mul u v) w = frobPairing η u (mul v w)
section DegreeZeroTQFT
variable {R : Type u} [CommRing R] {B : Type v} [Fintype B]
namespace CommutativeFrobeniusAlgebra
variable [DecidableEq B] {η : Matrix B B R} {b₀ : B}
@[ext] private structure MulElem (A : CommutativeFrobeniusAlgebra R B η b₀) where
  toVec : B → R
private instance instCommMonoidMulElem (A : CommutativeFrobeniusAlgebra R B η b₀) : CommMonoid
  (MulElem A) where
  one := ⟨Pi.single b₀ 1⟩
  mul x y := ⟨A.mul x.toVec y.toVec⟩
  mul_assoc x y z := MulElem.ext (A.mul_assoc x.toVec y.toVec z.toVec)
  one_mul x := MulElem.ext (A.one_mul x.toVec)
  mul_one x := MulElem.ext (by
    change A.mul x.toVec (Pi.single b₀ 1) = _; rw [A.mul_comm, A.one_mul])
  mul_comm x y := MulElem.ext (A.mul_comm x.toVec y.toVec)
/-- Right unitality `u ⋆ e_{b₀} = u`. -/
@[simp, grind =] theorem mul_one (A : CommutativeFrobeniusAlgebra R B η b₀) (u : B → R) :
    A.mul u (Pi.single b₀ 1) = u := by rw [A.mul_comm, A.one_mul]
/-- Canonical handle (Euler) element `H_A = ∑_{μ, ν} η^{μν} (e_μ ⋆ e_ν)` of a Frobenius algebra. -/
noncomputable def handleElement (A : CommutativeFrobeniusAlgebra R B η b₀) : B → R := ∑ μ : B, ∑ ν
  : B, η⁻¹ μ ν • A.mul (Pi.single μ 1) (Pi.single ν 1)
/-- Iterated `g`-th power `u^{⋆ g}` in `A`, starting at `u^{⋆ 0} = Pi.single b₀ 1`. -/
def powVec (A : CommutativeFrobeniusAlgebra R B η b₀) (u : B → R) : ℕ → (B → R)
  | 0 => Pi.single b₀ 1
  | g + 1 => A.mul (powVec A u g) u
/-- Addition law `u^{⋆ (g₁ + g₂)} = u^{⋆ g₁} ⋆ u^{⋆ g₂}` for `powVec`. -/
theorem powVec_add (A : CommutativeFrobeniusAlgebra R B η b₀) (u : B → R) (g₁ g₂ : ℕ) : A.powVec u
  (g₁ + g₂) = A.mul (A.powVec u g₁) (A.powVec u g₂) := by
  induction g₂ with
  | zero => simp [powVec]
  | succ g₂ ih =>
    change A.mul (A.powVec u (g₁ + g₂)) u = A.mul (A.powVec u g₁) (A.mul (A.powVec u g₂) u)
    rw [ih, A.mul_assoc]
/-- Ordered `n`-fold product `v_0 ⋆ ⋯ ⋆ v_{n-1}` in `A`. -/
def prodTuple (A : CommutativeFrobeniusAlgebra R B η b₀) : ∀ {n : ℕ}, (Fin n → (B → R)) → (B → R)
  | 0, _ => Pi.single b₀ 1
  | _ + 1, v => A.mul (prodTuple A (Fin.init v)) (v (Fin.last _))
private lemma mulElem_prodTuple (A : CommutativeFrobeniusAlgebra R B η b₀) : ∀ {n : ℕ} (v : Fin n →
  (B → R)), (⟨A.prodTuple v⟩ : MulElem A) = ∏ i : Fin n, (⟨v i⟩ : MulElem A)
  | 0, _ => by rw [univ_eq_empty, prod_empty]; rfl
  | n + 1, v => by
    rw [Fin.prod_univ_castSucc]
    exact congrArg (· * ⟨v (Fin.last n)⟩) (mulElem_prodTuple A (Fin.init v))
/-- Appending `u` at the end of `v` multiplies `A.prodTuple v` by `u`. -/
@[simp, grind =] theorem prodTuple_snoc (A : CommutativeFrobeniusAlgebra R B η b₀) {n : ℕ} (v : Fin
  n → (B → R)) (u : B → R) :
    A.prodTuple (Fin.snoc v u) = A.mul (A.prodTuple v) u := by simp [prodTuple, Fin.init_snoc]
/-- Concatenating tuples multiplies their `prodTuple` evaluations. -/
theorem prodTuple_append (A : CommutativeFrobeniusAlgebra R B η b₀) {n₁ n₂ : ℕ} (v₁ : Fin n₁ → (B →
  R)) (v₂ : Fin n₂ → (B → R)) : A.prodTuple (Fin.append v₁ v₂) = A.mul (A.prodTuple v₁)
  (A.prodTuple v₂) := congrArg MulElem.toVec (by
    change (⟨A.prodTuple (Fin.append v₁ v₂)⟩ : MulElem A) = ⟨A.prodTuple v₁⟩ * ⟨A.prodTuple v₂⟩
    rw [mulElem_prodTuple, mulElem_prodTuple, mulElem_prodTuple, ← finSumFinEquiv.prod_comp,
      Fintype.prod_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right])
/-- `prodTuple` is invariant under arbitrary marking bijections `Fin n₁ ≃ Fin n₂`. -/
theorem prodTuple_comp_equiv (A : CommutativeFrobeniusAlgebra R B η b₀) {n₁ n₂ : ℕ} (e : Fin n₁ ≃
  Fin n₂) (v : Fin n₂ → (B → R)) : A.prodTuple (v ∘ e) = A.prodTuple v := congrArg MulElem.toVec
  (by
    rw [mulElem_prodTuple, mulElem_prodTuple]; exact e.prod_comp fun j ↦ (⟨v j⟩ : MulElem A))
end CommutativeFrobeniusAlgebra
variable [DecidableEq B] {H : ModuliCurveCohomology.{u, w} R} {η : Matrix B B R} {b₀ : B}
/-- A **semisimple orthogonal idempotent basis** of a `CommutativeFrobeniusAlgebra`. -/
structure SemisimpleIdempotentBasis (A : CommutativeFrobeniusAlgebra R B η b₀) where
  /-- Canonical orthogonal idempotents `f_i ∈ B → R`. -/
  idempotent : B → (B → R)
  /-- Nonzero inverse-metric eigenvalues `Δ_i = η(f_i, f_i)⁻¹ ∈ Rˣ`. -/
  invMetricDiag : B → Rˣ
  /-- Idempotent orthogonality `f_i ⋆ f_j = δ_{ij} f_i`. -/
  mul_idempotent : ∀ i j : B, A.mul (idempotent i) (idempotent j) = if i = j then idempotent i else
    0
  /-- Partition of unity `∑_i f_i = e_{b₀}`. -/
  sum_idempotent : ∑ i : B, idempotent i = Pi.single b₀ 1
  /-- Orthogonal metric pairing `⟨f_i, f_j⟩_η = δ_{ij} Δ_i⁻¹`. -/
  pairing_idempotent : ∀ i j : B, frobPairing η (idempotent i) (idempotent j) = if i = j then
    (((invMetricDiag i)⁻¹ : Rˣ) : R) else 0
  /-- Coordinate expansion `u = ∑_i (Δ_i ⟨f_i, u⟩_η) • f_i` in the idempotent basis. -/
  basis_repr : ∀ u : B → R, u = ∑ i : B, ((((invMetricDiag i) : Rˣ) : R) * frobPairing η
    (idempotent i) u) • idempotent i
/-- Topological 2D TQFT scalar correlator `ω^{top}_{g, n}(v) = ⟨e_{b₀}, H_A^{⋆ g} ⋆ ∏ v_i⟩_η`. -/
noncomputable def tqftCorrelatorScalar (A : CommutativeFrobeniusAlgebra R B η b₀) (g n : ℕ) (v :
  Fin n → (B → R)) : R := frobPairing η (Pi.single b₀ 1) (A.mul (A.powVec A.handleElement g)
  (A.prodTuple v))
omit [Fintype B] in private lemma single_snoc_eq {n : ℕ} (c : Fin n → B) (μ : B) : (fun i : Fin (n
  + 1) ↦ (Pi.single (Fin.snoc (α := fun _ ↦ B) c μ i) (1 : R) : B → R)) = Fin.snoc (fun i ↦
  Pi.single (c i) 1) (Pi.single μ 1) :=
  funext (Fin.lastCases (by simp) fun _ ↦ by simp)
private lemma tqftCorrelatorScalar_zero_three (A : CommutativeFrobeniusAlgebra R B η b₀) (i j k :
  B) : tqftCorrelatorScalar A 0 3 (fun a ↦ Pi.single (![i, j, k] a) 1) = frobPairing η (A.mul
  (Pi.single i 1) (Pi.single j 1)) (Pi.single k 1) := by
  have hv : (fun a : Fin 3 ↦ (Pi.single (![i, j, k] a) (1 : R) : B → R)) = Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.elim0 : Fin 0 → (B → R)) (Pi.single i 1))
        (Pi.single j 1)) (Pi.single k 1) := by ext a; fin_cases a <;> rfl
  have hp0 : A.prodTuple (Fin.elim0 : Fin 0 → (B → R)) = Pi.single b₀ 1 := rfl
  have hw0 : A.powVec A.handleElement 0 = Pi.single b₀ 1 := rfl
  rw [hv, tqftCorrelatorScalar, hw0, A.one_mul, A.prodTuple_snoc, A.prodTuple_snoc,
    A.prodTuple_snoc, hp0, A.one_mul, ← A.frobenius_invariant, A.one_mul]
/-- Canonical **degree-zero CohFT** `tqftOfFrobeniusAlgebra` associated to a Frobenius algebra. -/
noncomputable def tqftOfFrobeniusAlgebra (hη : IsPoincareMetric η) (H : ModuliCurveCohomology.{u,
  w} R) (A : CommutativeFrobeniusAlgebra R B η b₀) : CohomologicalFieldTheory H η b₀ where
  correlator g n c := if 2 < 2 * g + n then algebraMap R (H.carrier g n) (tqftCorrelatorScalar A g
    n (fun i ↦ Pi.single (c i) 1)) else 0
  correlator_unstable _ _ hu _ := ite_eq_right (by omega)
  reindex_equivariant {g n₁ n₂} hstab e c := by
    have hn : n₁ = n₂ := Fintype.card_fin n₁ ▸ Fintype.card_fin n₂ ▸ Fintype.card_eq.mpr ⟨e⟩
    rw [ite_eq_left (by omega), ite_eq_left hstab, AlgEquiv.commutes]
    exact congrArg (algebraMap R (H.carrier g n₁) ∘ frobPairing η (Pi.single b₀ 1) ∘ A.mul
      (A.powVec A.handleElement g)) (A.prodTuple_comp_equiv e (fun j ↦ Pi.single (c j) 1)).symm
  sep_clutch g₁ g₂ n₁ n₂ hs₁ hs₂ c₁ c₂ := by
    simp only [ite_eq_left (show 2 < 2 * (g₁ + g₂) + (n₁ + n₂) by omega), ite_eq_left hs₁,
      ite_eq_left hs₂, AlgHom.commutes]
    let v₁ : Fin n₁ → (B → R) := fun i ↦ Pi.single (c₁ i) 1
    let v₂ : Fin n₂ → (B → R) := fun j ↦ Pi.single (c₂ j) 1
    have happ : (fun k ↦ (Pi.single (Fin.append c₁ c₂ k) (1 : R) : B → R)) = Fin.append v₁ v₂ := by
      ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;>
        simp [v₁, v₂, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
          Fin.append_right]
    simp_rw [single_snoc_eq, happ]
    have hrhs : (∑ μ : B, ∑ ν : B, η⁻¹ μ ν • ((algebraMap R (H.carrier g₁ (n₁ + 1))
      (tqftCorrelatorScalar A g₁ (n₁ + 1) (Fin.snoc v₁ (Pi.single μ 1)))) ⊗ₜ[R] (algebraMap R
      (H.carrier g₂ (n₂ + 1)) (tqftCorrelatorScalar A g₂ (n₂ + 1) (Fin.snoc v₂ (Pi.single ν 1))))))
      = algebraMap R _ (∑ μ : B, ∑ ν : B, η⁻¹ μ ν * tqftCorrelatorScalar A g₁ (n₁ + 1) (Fin.snoc v₁
      (Pi.single μ 1)) * tqftCorrelatorScalar A g₂ (n₂ + 1) (Fin.snoc v₂ (Pi.single ν 1))) := by
      rw [Algebra.algebraMap_eq_smul_one, sum_smul]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [sum_smul]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul_smul, smul_smul, mul_assoc]; rfl
    rw [hrhs]; congr 1
    have hfrob : ∀ (w : B → R) (μ : B), frobPairing η (Pi.single b₀ 1) (A.mul w (Pi.single μ 1)) =
        frobPairing η w (Pi.single μ 1) := fun w μ ↦ by rw [← A.frobenius_invariant, A.one_mul]
    simp_rw [tqftCorrelatorScalar, A.prodTuple_snoc, A.prodTuple_append, ← A.mul_assoc, hfrob,
      casimir_frobPairing hη, ← A.frobenius_invariant, A.one_mul]
    rw [A.powVec_add]; congr 1
    rw [A.mul_assoc, A.mul_comm (A.powVec A.handleElement g₂) (A.prodTuple v₁), ← A.mul_assoc]
  irr_clutch g n hs c := by
    let ηinv : B → B → R := fun μ ν ↦ η⁻¹ μ ν
    simp only [ite_eq_left (show 2 < 2 * (g + 1) + n by omega), ite_eq_left hs, AlgHom.commutes]
    let v : Fin n → (B → R) := fun i ↦ Pi.single (c i) 1
    simp_rw [single_snoc_eq]
    have hrhs : (∑ μ : B, ∑ ν : B, η⁻¹ μ ν • algebraMap R (H.carrier g (n + 2))
      (tqftCorrelatorScalar A g (n + 2) (Fin.snoc (Fin.snoc v (Pi.single μ 1)) (Pi.single ν 1)))) =
      algebraMap R (H.carrier g (n + 2)) (∑ μ : B, ∑ ν : B, ηinv μ ν * tqftCorrelatorScalar A g (n
      + 2) (Fin.snoc (Fin.snoc v (Pi.single μ 1)) (Pi.single ν 1))) := by
      simp_rw [Algebra.algebraMap_eq_smul_one, smul_smul, sum_smul]; rfl
    rw [hrhs]; congr 1; simp_rw [tqftCorrelatorScalar, A.prodTuple_snoc, A.mul_assoc]
    have hH_mul : A.mul (A.powVec A.handleElement (g + 1)) (A.prodTuple v) = ∑ μ : B, ∑ ν : B, ηinv
      μ ν • A.mul (A.powVec A.handleElement g) (A.mul (A.prodTuple v) (A.mul (Pi.single μ 1)
      (Pi.single ν 1))) := by
      change A.mul (A.mul (A.powVec A.handleElement g) (∑ μ : B, ∑ ν : B, ηinv μ ν • A.mul
        (Pi.single μ 1) (Pi.single ν 1))) (A.prodTuple v) = _
      rw [A.mul_assoc, A.mul_comm _ (A.prodTuple v), map_sum, map_sum]
      exact sum_congr rfl fun _ _ ↦ by
        rw [map_sum, map_sum]; exact sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul]
    rw [hH_mul, map_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [map_sum]; exact sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  flat_unit g n hs c := by
    rw [ite_eq_left (show 2 < 2 * g + (n + 1) by omega), ite_eq_left hs, AlgHom.commutes]
    refine congrArg (algebraMap R (H.carrier g (n + 1))) ?_
    rw [single_snoc_eq, tqftCorrelatorScalar, tqftCorrelatorScalar, A.prodTuple_snoc, A.mul_one]
  zero_three_unit b₁ b₂ := by
    rw [ite_eq_left (by omega)]; refine congrArg (algebraMap R (H.carrier 0 3)) ?_
    rw [tqftCorrelatorScalar_zero_three, A.frobenius_invariant, A.mul_one,
      frobPairing_single_single]
/-- Every `tqftOfFrobeniusAlgebra` is a degree-zero CohFT. -/
theorem isDegreeZero_tqftOfFrobeniusAlgebra (hη : IsPoincareMetric η) (H :
  ModuliCurveCohomology.{u, w} R) (A : CommutativeFrobeniusAlgebra R B η b₀) :
  (tqftOfFrobeniusAlgebra hη H A).IsDegreeZero := fun g n hs _ ↦ by
  dsimp only [tqftOfFrobeniusAlgebra]; rw [ite_eq_left hs, AlgHom.commutes]; rfl
private lemma constantCoeff_gwThirdDeriv_of_isDegreeZero [Algebra ℚ R] (Ω :
  CohomologicalFieldTheory H η b₀) (hdeg : Ω.IsDegreeZero) (i j k : B) :
  MvPowerSeries.constantCoeff (gwThirdDeriv (cohftGenusZeroPotential Ω) i j k) = H.degZeroProj 0 3
  (Ω.correlator 0 3 ![i, j, k]) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_gwThirdDeriv_cohftGenusZeroPotential]
  conv_lhs => rw [hdeg 0 3 (by omega) ![i, j, k]]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, H.topIntegral_zero_three_one, smul_eq_mul, mul_one]
/-- Underlying `CommutativeFrobeniusAlgebra` extracted from a degree-zero CohFT `Ω`. -/
noncomputable def frobeniusAlgebraOfDegreeZeroCohFT [Algebra ℚ R] (hη : IsPoincareMetric η) (Ω :
  CohomologicalFieldTheory H η b₀) (hdeg : Ω.IsDegreeZero) : CommutativeFrobeniusAlgebra R B η b₀
  :=
  let Φ := cohftGenusZeroPotential Ω
  let sc : B → B → B → R := fun i j m ↦ ∑ k : B, H.degZeroProj 0 3 (Ω.correlator 0 3 ![i, j, k]) *
    η⁻¹ k m
  let mulFun : (B → R) → (B → R) → B → R := fun u v m ↦ ∑ i : B, ∑ j : B, u i * v j * sc i j m
  let emb : (B → R) → (B → MvPowerSeries B R) := fun u i ↦ MvPowerSeries.C (u i)
  let ev : (B → MvPowerSeries B R) → (B → R) := fun F i ↦ MvPowerSeries.constantCoeff (F i)
  have hev_emb : ∀ u : B → R, ev (emb u) = u := fun u ↦ funext fun i ↦
    MvPowerSeries.constantCoeff_C (u i)
  have hev_qmul : ∀ F G : B → MvPowerSeries B R, ev (quantumMul Φ η F G) = mulFun (ev F) (ev G) :=
    fun F G ↦ funext fun m ↦ by
      simp only [ev, mulFun, sc, Φ, quantumMul_apply, gwStructureConst_def, map_sum, map_mul,
        MvPowerSeries.constantCoeff_C, constantCoeff_gwThirdDeriv_of_isDegreeZero Ω hdeg]
  have hev_pair : ∀ F G : B → MvPowerSeries B R, MvPowerSeries.constantCoeff (poincarePairing η F
    G) = frobPairing η (ev F) (ev G) := fun F G ↦ by
      simp only [poincarePairing_apply, frobPairing_apply, ev, map_sum, map_mul,
        MvPowerSeries.constantCoeff_C]
  { mul := LinearMap.mk₂ R mulFun (fun _ _ _ ↦ funext fun _ ↦ by simp only [mulFun, Pi.add_apply,
    add_mul, sum_add_distrib]) (fun _ _ _ ↦ funext fun _ ↦ by
        simp only [mulFun, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ _ ↦ funext fun _ ↦ by
        simp only [mulFun, Pi.add_apply, mul_add, add_mul, sum_add_distrib])
      (fun _ _ _ ↦ funext fun _ ↦ by
        simp only [mulFun, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    mul_comm := fun u v ↦ by
      simpa [LinearMap.mk₂_apply, hev_qmul, hev_emb] using congrArg ev (quantumMul_comm Φ η (emb u)
        (emb v))
    mul_assoc := fun u v w ↦ by
      have ha := (quantumMul_assoc_iff_satisfiesWDVV Φ hη).mpr
        (satisfiesWDVV_cohftGenusZeroPotential Ω) (emb u) (emb v) (emb w)
      simpa [LinearMap.mk₂_apply, hev_qmul, hev_emb] using congrArg ev ha
    one_mul := fun u ↦ by
      have hid := (quantumMul_left_id_iff_satisfiesFlatIdentity Φ hη b₀).mpr
        (satisfiesFlatIdentity_cohftGenusZeroPotential Ω) (emb u)
      have he1 : emb (Pi.single b₀ 1) = Pi.single b₀ 1 := funext fun i ↦ by
        by_cases h : i = b₀ <;> simp [emb, h]
      rw [← he1] at hid; simpa [LinearMap.mk₂_apply, hev_qmul, hev_emb] using congrArg ev hid
    frobenius_invariant := fun u v w ↦ by
      have hinv := poincarePairing_quantumMul_assoc Φ hη (emb u) (emb v) (emb w)
      simpa [LinearMap.mk₂_apply, hev_pair, hev_qmul, hev_emb] using congrArg
        MvPowerSeries.constantCoeff hinv }
private lemma eq_of_isDegreeZero_of_zero_three {Ω₁ Ω₂ : CohomologicalFieldTheory H η b₀} (hd₁ :
  Ω₁.IsDegreeZero) (hd₂ : Ω₂.IsDegreeZero) (h03 : ∀ c : Fin 3 → B, H.degZeroProj 0 3 (Ω₁.correlator
  0 3 c) = H.degZeroProj 0 3 (Ω₂.correlator 0 3 c)) : Ω₁ = Ω₂ := by
  have hdeg_eq : ∀ g n, 2 < 2 * g + n → ∀ c : Fin n → B, H.degZeroProj g n (Ω₁.correlator g n c) =
    H.degZeroProj g n (Ω₂.correlator g n c) := by
    intro g; induction g with
    | zero =>
      intro n hs; obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      induction m with
      | zero => exact h03
      | succ k ih =>
        have hlen : k + 1 + 3 = 2 + (k + 2) := by omega
        rw [hlen]; intro c
        let cL : Fin 2 → B := fun i ↦ c (Fin.castAdd (k + 2) i)
        let cR : Fin (k + 2) → B := fun j ↦ c (Fin.natAdd 2 j)
        have happ : c = Fin.append cL cR := by
          ext x; obtain ⟨i | j, rfl⟩ := (finSumFinEquiv (m := 2) (n := k + 2)).surjective x <;>
            simp [cL, cR, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
              Fin.append_right]
        have hexp : ∀ Ω : CohomologicalFieldTheory H η b₀, H.degZeroProj 0 (2 + (k + 2))
          (Ω.correlator 0 (2 + (k + 2)) (Fin.append cL cR)) = ∑ μ : B, ∑ ν : B, η⁻¹ μ ν *
          (H.degZeroProj 0 3 (Ω.correlator 0 3 (Fin.snoc cL μ)) * H.degZeroProj 0 (k + 3)
          (Ω.correlator 0 (k + 3) (Fin.snoc cR ν))) := fun Ω ↦ by
          rw [← H.degZeroProj_sepPullback 0 0 2 (k + 2), Ω.sep_clutch 0 0 2 (k + 2) (by omega)
            (by omega) , map_sum]
          refine sum_congr rfl fun _ _ ↦ ?_; rw [map_sum]; refine sum_congr rfl fun _ _ ↦ ?_
          rw [map_smul, tensorBilinearLift_tmul, smul_eq_mul]; rfl
        rw [happ, hexp Ω₁, hexp Ω₂]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [h03, ih (by omega)]
    | succ g ihg =>
      intro n _ c
      have hexp : ∀ Ω : CohomologicalFieldTheory H η b₀, H.degZeroProj (g + 1) n (Ω.correlator (g +
        1) n c) = ∑ μ : B, ∑ ν : B, η⁻¹ μ ν * H.degZeroProj g (n + 2) (Ω.correlator g (n + 2)
        (Fin.snoc (Fin.snoc c μ) ν)) := fun Ω ↦ by
          rw [← H.degZeroProj_irrPullback g n, Ω.irr_clutch g n (by omega), map_sum]
          refine sum_congr rfl fun _ _ ↦ ?_
          rw [map_sum]; exact sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hexp Ω₁, hexp Ω₂]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [ihg (n + 2) (by omega)]
  ext g n c
  by_cases hs : 2 < 2 * g + n
  · rw [hd₁ g n hs c, hd₂ g n hs c, hdeg_eq g n hs c]
  · rw [Ω₁.correlator_unstable g n (by omega), Ω₂.correlator_unstable g n (by omega)]
/-- **Classification of Degree-Zero CohFTs as 2D TQFTs and Semisimple Diagonalization**. -/
theorem degree_zero_cohft_is_2d_tqft [Algebra ℚ R] (hη : IsPoincareMetric η) : (∀ A :
  CommutativeFrobeniusAlgebra R B η b₀, (tqftOfFrobeniusAlgebra hη H A).IsDegreeZero ∧
  frobeniusAlgebraOfDegreeZeroCohFT hη (tqftOfFrobeniusAlgebra hη H A)
  (isDegreeZero_tqftOfFrobeniusAlgebra hη H A) = A) ∧ (∀ (Ω : CohomologicalFieldTheory H η b₀)
  (hdeg : Ω.IsDegreeZero), tqftOfFrobeniusAlgebra hη H (frobeniusAlgebraOfDegreeZeroCohFT hη Ω
  hdeg) = Ω) ∧ (∀ (A : CommutativeFrobeniusAlgebra R B η b₀) (s : SemisimpleIdempotentBasis A) (g n
  : ℕ) (idx : Fin (n + 1) → B), tqftCorrelatorScalar A g (n + 1) (fun k ↦ s.idempotent (idx k)) =
  if ∀ k : Fin (n + 1), idx k = idx 0 then (((s.invMetricDiag (idx 0)) ^ ((g : ℤ) - 1) : Rˣ) : R)
  else 0) := by
  have hc3_tqft : ∀ (A : CommutativeFrobeniusAlgebra R B η b₀) (i j k : B), H.degZeroProj 0 3
    ((tqftOfFrobeniusAlgebra hη H A).correlator 0 3 ![i, j, k]) = frobPairing η (A.mul (Pi.single i
    1) (Pi.single j 1)) (Pi.single k 1) := fun A i j k ↦ by
    dsimp only [tqftOfFrobeniusAlgebra]; rw [ite_eq_left (by omega), AlgHom.commutes]
    exact tqftCorrelatorScalar_zero_three A i j k
  refine ⟨fun A ↦ ⟨isDegreeZero_tqftOfFrobeniusAlgebra hη H A, ?_⟩, ?_, ?_⟩
  · apply CommutativeFrobeniusAlgebra.ext
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ funext fun m ↦ ?_
    dsimp only [frobeniusAlgebraOfDegreeZeroCohFT, LinearMap.mk₂_apply]
    have hmul_ij : ∀ i j : B, (∑ k : B, H.degZeroProj 0 3 ((tqftOfFrobeniusAlgebra hη H
      A).correlator 0 3 ![i, j, k]) * η⁻¹ k m) = A.mul (Pi.single i 1) (Pi.single j 1) m := fun i j
      ↦ by
      calc (∑ k : B, H.degZeroProj 0 3 ((tqftOfFrobeniusAlgebra hη H A).correlator 0 3 ![i, j, k])
             * η⁻¹ k m)
          = ∑ k : B, η⁻¹ m k * frobPairing η (A.mul (Pi.single i 1) (Pi.single j 1)) (Pi.single k
            1) :=
            sum_congr rfl fun k _ ↦ by rw [hc3_tqft A, hη.isSymm_inv.apply k m, mul_comm]
        _ = A.mul (Pi.single i 1) (Pi.single j 1) m := sum_inv_mul_frobPairing_single hη _ m
    have hlhs : (∑ i : B, ∑ j : B, u i * v j * ∑ k : B, H.degZeroProj 0 3 ((tqftOfFrobeniusAlgebra
      hη H A).correlator 0 3 ![i, j, k]) * η⁻¹ k m) = ∑ i : B, ∑ j : B, u i * v j * A.mul
      (Pi.single i 1) (Pi.single j 1) m :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hmul_ij i j]
    rw [hlhs]
    have hpi : ∀ w : B → R, w = ∑ i : B, w i • Pi.single i 1 := fun w ↦ funext fun p ↦ by
      rw [Finset.sum_apply, sum_eq_single p (fun _ _ hip ↦ by simp [Pi.single_eq_of_ne hip.symm])
        (fun h ↦ absurd (mem_univ p) h)]; simp
    conv_rhs => rw [hpi u, hpi v]
    rw [LinearMap.map_sum₂, Finset.sum_apply]; refine sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul₂, Pi.smul_apply, map_sum, Finset.sum_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
  · intro Ω hdeg
    let A := frobeniusAlgebraOfDegreeZeroCohFT hη Ω hdeg
    refine eq_of_isDegreeZero_of_zero_three (isDegreeZero_tqftOfFrobeniusAlgebra hη H A) hdeg fun c
      ↦ ?_
    have hc : c = ![c 0, c 1, c 2] := by ext a; fin_cases a <;> rfl
    rw [hc, hc3_tqft A]
    have hps := congrArg MvPowerSeries.constantCoeff (poincarePairing_quantumMul_single
      (cohftGenusZeroPotential Ω) hη (c 0) (c 1) (c 2))
    rw [constantCoeff_gwThirdDeriv_of_isDegreeZero Ω hdeg] at hps
    refine Eq.trans ?_ hps
    simp only [poincarePairing_apply, frobPairing_apply, A, frobeniusAlgebraOfDegreeZeroCohFT,
      LinearMap.mk₂_apply, quantumMul_apply, gwStructureConst_def, map_sum, map_mul,
      MvPowerSeries.constantCoeff_C, constantCoeff_gwThirdDeriv_of_isDegreeZero Ω hdeg]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hs : ∀ b x : B, MvPowerSeries.constantCoeff ((Pi.single b (1 : MvPowerSeries B R) : B →
      MvPowerSeries B R) x) =
        (Pi.single b (1 : R) : B → R) x := fun b x ↦ by by_cases h : x = b <;> simp [h]
    simp [hs]
  · intro A s g n idx
    let ηinv : B → B → R := fun μ ν ↦ η⁻¹ μ ν
    have hmul_sc : ∀ (r₁ r₂ : R) (i j : B), A.mul (r₁ • s.idempotent i) (r₂ • s.idempotent j) = if
      i = j then (r₁ * r₂) • s.idempotent i else 0 := fun r₁ r₂ i j ↦ by
      rw [LinearMap.map_smul₂, map_smul, s.mul_idempotent, smul_smul]
      by_cases hij : i = j <;> simp [hij]
    have hH : A.handleElement = ∑ i : B, (((s.invMetricDiag i) : Rˣ) : R) • s.idempotent i := by
      conv_lhs => rw [s.basis_repr A.handleElement]
      refine sum_congr rfl fun i _ ↦ ?_
      have hmul_id : ∀ μ : B, A.mul (s.idempotent i) (Pi.single μ 1) = ((((s.invMetricDiag i) : Rˣ)
        : R) * frobPairing η (s.idempotent i) (Pi.single μ 1)) • s.idempotent i := fun μ ↦ by
        conv_lhs => rw [s.basis_repr (Pi.single μ 1)]
        rw [map_sum, sum_eq_single i
          (fun j _ hji ↦ by rw [map_smul, s.mul_idempotent, ite_eq_right hji.symm, smul_zero]) (fun
          h ↦ absurd (mem_univ i) h), map_smul, s.mul_idempotent, ite_eq_left rfl]
      have hpair_H : frobPairing η (s.idempotent i) A.handleElement = 1 := by
        rw [show A.handleElement = ∑ μ : B, ∑ ν : B, ηinv μ ν • A.mul (Pi.single μ 1) (Pi.single ν
          1) from rfl, map_sum]
        simp_rw [map_sum, map_smul, smul_eq_mul, ← A.frobenius_invariant, hmul_id,
          LinearMap.map_smul₂, smul_eq_mul]
        calc (∑ μ : B, ∑ ν : B, ηinv μ ν * ((((s.invMetricDiag i) : Rˣ) : R) * frobPairing η
               (s.idempotent i) (Pi.single μ 1) * frobPairing η (s.idempotent i) (Pi.single ν 1)))
            = (((s.invMetricDiag i) : Rˣ) : R) * ∑ μ : B, ∑ ν : B, η⁻¹ μ ν * frobPairing η
              (s.idempotent i) (Pi.single μ 1) * frobPairing η (s.idempotent i) (Pi.single ν 1)
              := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ ?_
              rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by dsimp only [ηinv]; ring
          _ = 1 := by
              rw [casimir_frobPairing hη, s.pairing_idempotent i i, ite_eq_left rfl, Units.mul_inv]
      rw [hpair_H, mul_one]
    have hHg : ∀ m : ℕ, A.powVec A.handleElement m = ∑ i : B, ((((s.invMetricDiag i) : Rˣ) : R) ^
      m) • s.idempotent i := fun m ↦ by
      induction m with
      | zero => simp [CommutativeFrobeniusAlgebra.powVec, ← s.sum_idempotent]
      | succ m ihm =>
        rw [CommutativeFrobeniusAlgebra.powVec, ihm, hH, LinearMap.map_sum₂]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, sum_eq_single i (fun _ _ hji ↦ by rw [hmul_sc, ite_eq_right hji.symm]) (fun h
          ↦ absurd (mem_univ i) h), hmul_sc, ite_eq_left rfl, pow_succ]
    have hprod_idx : ∀ {m : ℕ} (w : Fin (m + 1) → B), A.prodTuple (fun k ↦ s.idempotent (w k)) = if
      ∀ k, w k = w 0 then s.idempotent (w 0) else 0 := by
      intro m; induction m with
      | zero =>
        intro w; rw [ite_eq_left fun k : Fin 1 ↦ by rw [Fin.eq_zero k]]
        exact A.one_mul (s.idempotent (w 0))
      | succ m ihm =>
        intro w
        have hstep : A.prodTuple (fun k : Fin (m + 2) ↦ s.idempotent (w k)) = A.mul (A.prodTuple
          (fun k : Fin (m + 1) ↦ s.idempotent (w k.castSucc))) (s.idempotent (w (Fin.last (m +
          1)))) := rfl
        rw [hstep, ihm (fun k ↦ w k.castSucc)]
        change A.mul (if ∀ k : Fin (m + 1), w k.castSucc = w 0 then s.idempotent (w 0) else 0) _ = _
        by_cases hinit : ∀ k : Fin (m + 1), w k.castSucc = w 0
        · rw [ite_eq_left hinit, s.mul_idempotent]
          by_cases hlast : w 0 = w (Fin.last (m + 1))
          · rw [ite_eq_left hlast, ite_eq_left (Fin.lastCases hlast.symm hinit)]
          · rw [ite_eq_right hlast, ite_eq_right fun h ↦ hlast (h (Fin.last (m + 1))).symm]
        · rw [ite_eq_right hinit, map_zero, LinearMap.zero_apply, ite_eq_right fun h ↦ hinit fun k
            ↦ h k.castSucc]
    rw [tqftCorrelatorScalar, hHg g, hprod_idx idx]
    by_cases hall : ∀ k : Fin (n + 1), idx k = idx 0
    · rw [ite_eq_left hall, ite_eq_left hall, map_sum, LinearMap.sum_apply, sum_eq_single (idx 0)
        (fun i _ hi ↦ by rw [LinearMap.map_smul₂, s.mul_idempotent, ite_eq_right hi, smul_zero])
        (fun h ↦ absurd (mem_univ _) h), LinearMap.map_smul₂, s.mul_idempotent, ite_eq_left rfl,
        map_smul, smul_eq_mul, show s.idempotent (idx 0) = A.mul (s.idempotent (idx 0))
        (s.idempotent (idx 0)) by rw [s.mul_idempotent, ite_eq_left rfl], ← A.frobenius_invariant,
        A.one_mul, s.pairing_idempotent (idx 0) (idx 0), ite_eq_left rfl, sub_eq_add_neg, zpow_add,
        zpow_natCast, zpow_neg_one, Units.val_mul, Units.val_pow_eq_pow_val]
    · rw [ite_eq_right hall, ite_eq_right hall, map_zero, map_zero]
end DegreeZeroTQFT

/-! ### 6. Rank-1 Hodge CohFT Witness `c(u 𝔼) = 1 + u λ_1 + ⋯ + u^g λ_g` -/
section HodgeCohFTWitness
variable {R : Type u} [CommRing R]
/-- Total Chern polynomial `c(u 𝔼) = ∑_{k = 0}^g u^k λ_k ∈ H^•(M̄_{g, n}; R)` of `𝔼_g`. -/
def hodgeTotalChern (H : ModuliCurveCohomology.{u, w} R) (g n : ℕ) (u : R) : H.carrier g n := ∑ k ∈
  range (g + 1), (u ^ k) • H.hodgeLambda g n k
private theorem sepPullback_hodgeTotalChern (H : ModuliCurveCohomology.{u, w} R) (g₁ g₂ n₁ n₂ : ℕ)
  (u : R) : H.sepPullback g₁ g₂ n₁ n₂ (hodgeTotalChern H (g₁ + g₂) (n₁ + n₂) u) = hodgeTotalChern H
  g₁ (n₁ + 1) u ⊗ₜ[R] hodgeTotalChern H g₂ (n₂ + 1) u := by
  simp only [hodgeTotalChern, map_sum, map_smul, H.sepPullback_hodgeLambda, smul_sum]
  rw [TensorProduct.sum_tmul]; simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
  let f : ℕ × ℕ → H.carrier g₁ (n₁ + 1) ⊗[R] H.carrier g₂ (n₂ + 1) := fun ab ↦ (u ^ (ab.1 + ab.2))
    • (H.hodgeLambda g₁ (n₁ + 1) ab.1 ⊗ₜ[R] H.hodgeLambda g₂ (n₂ + 1) ab.2)
  have h1 : (∑ a ∈ range (g₁ + 1), ∑ b ∈ range (g₂ + 1), (u ^ a * u ^ b) • (H.hodgeLambda g₁ (n₁ +
    1) a ⊗ₜ[R] H.hodgeLambda g₂ (n₂ + 1) b)) = ∑ ab ∈ range (g₁ + 1) ×ˢ range (g₂ + 1), f ab := by
    rw [← sum_product']; exact sum_congr rfl fun _ _ ↦ by dsimp [f]; rw [pow_add]
  have h2 : (∑ k ∈ range (g₁ + g₂ + 1), ∑ ab ∈ antidiagonal k, (u ^ k) • (H.hodgeLambda g₁ (n₁ + 1)
    ab.1 ⊗ₜ[R] H.hodgeLambda g₂ (n₂ + 1) ab.2)) = ∑ ab ∈ (range (g₁ + g₂ + 1)).biUnion
    antidiagonal, f ab := by
    rw [sum_biUnion (fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1a h2a ↦ hne ((mem_antidiagonal.mp
      h1a).symm.trans (mem_antidiagonal.mp h2a)))]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hab ↦ by
      dsimp [f]; rw [mem_antidiagonal.mp hab]
  rw [h1, h2]; symm; refine sum_subset (fun ab hab ↦ ?_) (fun ab _ hnot ↦ ?_)
  · rcases mem_product.mp hab with ⟨ha, hb⟩; rw [mem_range] at ha hb
    exact mem_biUnion.mpr ⟨ab.1 + ab.2, mem_range.mpr (by omega), mem_antidiagonal.mpr rfl⟩
  · rw [mem_product, not_and_or] at hnot; rcases hnot with ha | hb
    · dsimp [f]; rw [H.hodgeLambda_gt (show g₁ < ab.1 by simp [mem_range] at ha; omega),
        TensorProduct.zero_tmul, smul_zero]
    · dsimp [f]; rw [H.hodgeLambda_gt (show g₂ < ab.2 by simp [mem_range] at hb; omega),
        TensorProduct.tmul_zero, smul_zero]
private theorem irrPullback_hodgeTotalChern (H : ModuliCurveCohomology.{u, w} R) (g n : ℕ) (u : R)
  : H.irrPullback g n (hodgeTotalChern H (g + 1) n u) = hodgeTotalChern H g (n + 2) u := by
  simp only [hodgeTotalChern, map_sum, map_smul, H.irrPullback_hodgeLambda]
  rw [sum_range_succ, H.hodgeLambda_gt (Nat.lt_succ_self g), smul_zero, add_zero]
/-- **Rank-1 Hodge CohFT** `Ω_{g, n}(1^{⊗ n}) = c(u 𝔼) = ∑_{k=0}^g u^k λ_k` on `B = Unit`. -/
noncomputable def hodgeCohFT (H : ModuliCurveCohomology.{u, w} R) (u : R) :
  CohomologicalFieldTheory H (1 : Matrix Unit Unit R) () where
  correlator g n _ := if 2 < 2 * g + n then hodgeTotalChern H g n u else 0
  correlator_unstable _ _ hu _ := ite_eq_right (by omega)
  reindex_equivariant {g n₁ n₂} hstab e _ := by
    have hn : n₁ = n₂ := Fintype.card_fin n₁ ▸ Fintype.card_fin n₂ ▸ Fintype.card_eq.mpr ⟨e⟩
    rw [ite_eq_left (by omega), ite_eq_left hstab]
    simp [hodgeTotalChern, map_sum, map_smul, H.reindexPullback_hodgeLambda]
  sep_clutch g₁ g₂ n₁ n₂ hs₁ hs₂ _ _ := by
    simp only [ite_eq_left (show 2 < 2 * (g₁ + g₂) + (n₁ + n₂) by omega), ite_eq_left hs₁,
      ite_eq_left hs₂, Fintype.univ_punit, sum_singleton, inv_one, Matrix.one_apply_eq, one_smul]
    exact sepPullback_hodgeTotalChern H g₁ g₂ n₁ n₂ u
  irr_clutch g n hs _ := by
    simp only [ite_eq_left (show 2 < 2 * (g + 1) + n by omega), ite_eq_left hs, Fintype.univ_punit,
      sum_singleton, inv_one, Matrix.one_apply_eq, one_smul]
    exact irrPullback_hodgeTotalChern H g n u
  flat_unit g n hs _ := by
    rw [ite_eq_left (show 2 < 2 * g + (n + 1) by omega), ite_eq_left hs]
    simp [hodgeTotalChern, map_sum, map_smul, H.forgetPullback_hodgeLambda]
  zero_three_unit _ _ := by
    rw [ite_eq_left (by omega) , hodgeTotalChern, sum_range_one, pow_zero, one_smul,
      H.hodgeLambda_zero, Matrix.one_apply_eq, map_one]
/-- **Rank-1 Hodge CohFT Witness**: evaluates `c(u 𝔼)` and `∫_{M̄_{1, 1}} Ω_{1, 1} = u / 24`. -/
theorem hodge_cohft_witness [Algebra ℚ R] (u : R) : (∀ (H : ModuliCurveCohomology.{u, w} R) (g n :
  ℕ), 2 < 2 * g + n → ∀ c : Fin n → Unit, (hodgeCohFT H u).correlator g n c = ∑ k ∈ range (g + 1),
  (u ^ k) • H.hodgeLambda g n k) ∧ (∀ c : Fin 1 → Unit, (hodgeModuliCohomology R).topIntegral 1 1
  ((hodgeCohFT (hodgeModuliCohomology R) u).correlator 1 1 c) = u * algebraMap ℚ R (1 / 24 : ℚ)) ∧
  (u ≠ 0 → ¬ (hodgeCohFT (hodgeModuliCohomology R) u).IsDegreeZero) := by
  refine ⟨fun _ _ _ hs _ ↦ ite_eq_left hs, fun _ ↦ ?_, fun hu hdeg ↦ ?_⟩
  · dsimp only [hodgeCohFT]
    rw [ite_eq_left (by omega) , hodgeTotalChern, sum_range_succ, sum_range_one, pow_zero, pow_one,
      one_smul, (hodgeModuliCohomology R).hodgeLambda_zero, map_add, map_smul,
      hodgeModuliCohomology_topIntegral_lambda_one_one, smul_eq_mul, (hodgeModuliCohomology
      R).topIntegral_one_of_ne 1 1 (by decide) , zero_add]
  · have h11 := hdeg 1 1 (by omega) (fun _ ↦ ()); dsimp only [hodgeCohFT] at h11
    rw [ite_eq_left (by omega) , hodgeTotalChern, sum_range_succ, sum_range_one, pow_zero, pow_one,
      one_smul, (hodgeModuliCohomology R).hodgeLambda_zero] at h11
    have hdeg1 : (hodgeModuliCohomology R).degZeroProj 1 1 (1 + u • (hodgeModuliCohomology
      R).hodgeLambda 1 1 1) = 1 := by
      rw [map_add, map_one, map_smul, (hodgeModuliCohomology R).degZeroProj_hodgeLambda_pos
        Nat.one_pos, smul_zero, add_zero]
    rw [hdeg1, map_one] at h11
    have hcoeff := congrArg (MvPolynomial.lcoeff R (Finsupp.single (0 : Fin 1) 1)) h11
    simp only [MvPolynomial.lcoeff_apply, hodgeModuliCohomology, hodgeChernPoly, Fin.prod_univ_one,
      Polynomial.coeff_add, Polynomial.coeff_one, one_ne_zero, ite_false, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at hcoeff
    change (1 : MvPolynomial (Fin 1) R).coeff (Finsupp.single 0 1) + u * (MvPolynomial.X (0 : Fin
      1) : MvPolynomial (Fin 1) R).coeff (Finsupp.single 0 1) = (1 : MvPolynomial (Fin 1) R).coeff
      (Finsupp.single 0 1) at hcoeff
    rw [MvPolynomial.coeff_X_same, mul_one, add_eq_left] at hcoeff
    exact hu hcoeff
end HodgeCohFTWitness
end AlgebraicGeometry.ModuliCurveK3
