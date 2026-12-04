module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Kashiwara–Vergne Pluriharmonic Differential Operators and Unitary Tensor Factorization

This module develops Kashiwara–Vergne's pluriharmonic differential system, Fock–Fischer duality,
orthogonal direct-sum decomposition, bidegree-$(1, 1)$ pluriharmonic dimension bounds,
finite-dimensional $\mathrm{U}(p)$-isotypic highest-weight harmonic subspaces, and closed ground
realizations for the real unitary dual pair $(\mathrm{U}(p), \mathrm{U}(r, r))$ with $1 \le p$
and $2 \le r$.

## References

* M. Kashiwara and M. Vergne, *On the Segal-Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–47, Theorems 6.3 and 7.2.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535–552,
  Theorem 2 and Section 4.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace RepresentationTheory.RealReductive.UnitaryJointHarmonic

/-! ### Matrix oscillator coordinates and bi-homogeneous polynomial spaces -/

/-- Holomorphic matrix coordinate polynomial $z_{a, j}$. -/
def holoVar (p r : ℕ) (a : Fin p) (j : Fin r) : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  MvPolynomial.X (Sum.inl (a, j))

/-- Conjugate-holomorphic matrix coordinate polynomial $w_{b, j}$. -/
def antiVar (p r : ℕ) (b : Fin p) (j : Fin r) : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  MvPolynomial.X (Sum.inr (b, j))

/-- Holomorphic row degree $\deg_{z, a}(m) = \sum_{j = 1}^r m(z_{a, j})$. -/
def rowHoloDeg {p r : ℕ} (a : Fin p) (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) : ℕ :=
  ∑ j : Fin r, m (Sum.inl (a, j))

/-- Antiholomorphic row degree $\deg_{w, b}(m) = \sum_{j = 1}^r m(w_{b, j})$. -/
def rowAntiDeg {p r : ℕ} (b : Fin p) (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) : ℕ :=
  ∑ j : Fin r, m (Sum.inr (b, j))

/-- Total holomorphic degree $\deg_Z(m) = \sum_{a, j} m(z_{a, j})$. -/
def totalHoloDeg {p r : ℕ} (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) : ℕ :=
  ∑ x : Fin p × Fin r, m (Sum.inl x)

/-- Total antiholomorphic degree $\deg_W(m) = \sum_{b, j} m(w_{b, j})$. -/
def totalAntiDeg {p r : ℕ} (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) : ℕ :=
  ∑ x : Fin p × Fin r, m (Sum.inr x)

/-- Zero multi-index holomorphic degree law. -/
@[scoped simp]
theorem totalHoloDeg_zero (p r : ℕ) :
    totalHoloDeg (0 : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) = 0 := by simp [totalHoloDeg]

/-- Additivity and row-sum decomposition of holomorphic and antiholomorphic bidegrees. -/
theorem bidegree_add_and_row_sum {p r : ℕ} (m₁ m₂ : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) :
    totalHoloDeg (m₁ + m₂) = totalHoloDeg m₁ + totalHoloDeg m₂ ∧
      totalAntiDeg (m₁ + m₂) = totalAntiDeg m₁ + totalAntiDeg m₂ ∧
      (∑ a : Fin p, rowHoloDeg a m₁) = totalHoloDeg m₁ ∧
      (∑ b : Fin p, rowAntiDeg b m₁) = totalAntiDeg m₁ :=
  ⟨by simp only [totalHoloDeg, Finsupp.add_apply, Finset.sum_add_distrib],
   by simp only [totalAntiDeg, Finsupp.add_apply, Finset.sum_add_distrib],
   (Fintype.sum_prod_type' _).symm, (Fintype.sum_prod_type' _).symm⟩

private theorem single_bideg {p r : ℕ} (x : Fin p × Fin r) :
    (totalHoloDeg (Finsupp.single (Sum.inl x) 1 : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) = 1 ∧
      totalAntiDeg (Finsupp.single (Sum.inl x) 1 : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) = 0) ∧
    (totalHoloDeg (Finsupp.single (Sum.inr x) 1 : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) = 0 ∧
      totalAntiDeg (Finsupp.single (Sum.inr x) 1 : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) = 1) := by
  refine ⟨⟨?_, Finset.sum_eq_zero (fun _ _ => by simp)⟩,
    ⟨Finset.sum_eq_zero (fun _ _ => by simp), ?_⟩⟩
  · rw [totalHoloDeg, Finset.sum_eq_single x]
    · simp
    · exact fun y _ hne => by
        simp [show Sum.inl x ≠ (Sum.inl y : _ ⊕ _) from fun h => hne (Sum.inl.inj h).symm]
    · exact fun h => False.elim (h (Finset.mem_univ x))
  · rw [totalAntiDeg, Finset.sum_eq_single x]
    · simp
    · exact fun y _ hne => by
        simp [show Sum.inr x ≠ (Sum.inr y : _ ⊕ _) from fun h => hne (Sum.inr.inj h).symm]
    · exact fun h => False.elim (h (Finset.mem_univ x))

/-- The bi-homogeneous complex polynomial subspace $\mathcal{P}_{d_1, d_2}$. -/
def bihomogSpace (p r d₁ d₂ : ℕ) :
    Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) where
  carrier := {P | ∀ m ∈ P.support, totalHoloDeg m = d₁ ∧ totalAntiDeg m = d₂}
  zero_mem' := fun _ hm => by simp at hm
  add_mem' := fun {P Q} hP hQ m hm =>
    (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP m) (hQ m)
  smul_mem' := fun _ {P} hP m hm => hP m (MvPolynomial.support_smul hm)

private theorem monomial_mem_bihomog {p r : ℕ}
    (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial m c ∈ bihomogSpace p r (totalHoloDeg m) (totalAntiDeg m) :=
  fun _ hn => (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn)) ▸ ⟨rfl, rfl⟩

/-- Multiplication of bi-homogeneous polynomials adds their bidegrees. -/
theorem bihomogSpace_mul_mem {p r d₁ d₂ e₁ e₂ : ℕ}
    {P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ}
    (hP : P ∈ bihomogSpace p r d₁ d₂) (hQ : Q ∈ bihomogSpace p r e₁ e₂) :
    P * Q ∈ bihomogSpace p r (d₁ + e₁) (d₂ + e₂) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [(bidegree_add_and_row_sum m₁ m₂).1, (bidegree_add_and_row_sum m₁ m₂).2.1,
    (hP m₁ hm₁).1, (hQ m₂ hm₂).1, (hP m₁ hm₁).2, (hQ m₂ hm₂).2]
  exact ⟨rfl, rfl⟩

/-- Every bi-homogeneous polynomial subspace $\mathcal{P}_{d_1, d_2}$ is finite-dimensional. -/
scoped instance instFiniteBihomog (p r d₁ d₂ : ℕ) :
    FiniteDimensional ℂ (bihomogSpace p r d₁ d₂) := by
  let emb : ((Fin p × Fin r ⊕ Fin p × Fin r) → Fin (d₁ + d₂ + 1)) →
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ := fun f =>
    MvPolynomial.monomial
      (Finsupp.onFinset Finset.univ (fun v => (f v).val) (fun v _ => Finset.mem_univ v)) 1
  have hsub : bihomogSpace p r d₁ d₂ ≤ Submodule.span ℂ (Set.range emb) := fun P hP => by
    rw [P.as_sum]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    have hb : ∀ v, m v < d₁ + d₂ + 1 := by
      rintro (x | y)
      · have hle := Finset.single_le_sum (f := fun u => m (Sum.inl u))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have hd := (hP m hm).1
        change m (Sum.inl x) ≤ totalHoloDeg m at hle
        omega
      · have hle := Finset.single_le_sum (f := fun u => m (Sum.inr u))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        have hd := (hP m hm).2
        change m (Sum.inr y) ≤ totalAntiDeg m at hle
        omega
    rw [show MvPolynomial.monomial m (P.coeff m) = (P.coeff m) • MvPolynomial.monomial m 1 from
      MvPolynomial.ext _ _ (fun _ => by simp [MvPolynomial.coeff_monomial])]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun v => ⟨m v, hb v⟩,
      congrArg (fun g => MvPolynomial.monomial g (1 : ℂ)) (Finsupp.ext (fun _ => rfl))⟩)
  have hfin : Module.Finite ℂ (Submodule.span ℂ (Set.range emb)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range emb))
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

/-- Holomorphic and antiholomorphic coordinate membership in `bihomogSpace`. -/
theorem coord_mem_bihomog (p r : ℕ) (a b : Fin p) (j : Fin r) :
    holoVar p r a j ∈ bihomogSpace p r 1 0 ∧ antiVar p r b j ∈ bihomogSpace p r 0 1 :=
  ⟨fun _ hm =>
    (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ (single_bideg (a, j)).1,
   fun _ hm =>
    (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ (single_bideg (b, j)).2⟩

/-! ### Kashiwara–Vergne mixed Laplacians, Gram multipliers, and oscillator commutators -/

/-- Holomorphic partial derivative $\partial / \partial z_{a, j}$. -/
def holoDeriv (p r : ℕ) (a : Fin p) (j : Fin r) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  (MvPolynomial.pderiv (Sum.inl (a, j))).toLinearMap

/-- Conjugate-holomorphic partial derivative $\partial / \partial w_{b, j}$. -/
def antiDeriv (p r : ℕ) (b : Fin p) (j : Fin r) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  (MvPolynomial.pderiv (Sum.inr (b, j))).toLinearMap

/-- Canonical action of `holoDeriv` on `holoVar`. -/
@[scoped simp]
theorem holoDeriv_self (p r : ℕ) (a : Fin p) (j : Fin r) :
    holoDeriv p r a j (holoVar p r a j) = 1 := by simp [holoDeriv, holoVar]

/-- Canonical action of `antiDeriv` on `antiVar`. -/
@[scoped simp]
theorem antiDeriv_self (p r : ℕ) (b : Fin p) (j : Fin r) :
    antiDeriv p r b j (antiVar p r b j) = 1 := by simp [antiDeriv, antiVar]

/-- The Kashiwara–Vergne $(a, b)$-mixed Laplacian contraction $\Delta_{a, b}$. -/
def mixedLaplacian (p r : ℕ) (a b : Fin p) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ j : Fin r, (holoDeriv p r a j).comp (antiDeriv p r b j)

/-- The $\mathrm{U}(r, r)$-invariant $(a, b)$-Gram polynomial $M_{a, b}(Z, W)$. -/
def gramPoly (p r : ℕ) (a b : Fin p) : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ j : Fin r, holoVar p r a j * antiVar p r b j

/-- Multiplication operator by the Gram polynomial $M_{a, b}(Z, W)$. -/
def gramMultiplier (p r : ℕ) (a b : Fin p) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  LinearMap.mulLeft ℂ (gramPoly p r a b)

/-- Holomorphic polarized row Euler operator $E^z_{a, b}$. -/
def holoEuler (p r : ℕ) (a b : Fin p) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ j : Fin r, (LinearMap.mulLeft ℂ (holoVar p r a j)).comp (holoDeriv p r b j)

/-- Conjugate-holomorphic polarized row Euler operator $E^w_{a, b}$. -/
def antiEuler (p r : ℕ) (a b : Fin p) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ j : Fin r, (LinearMap.mulLeft ℂ (antiVar p r a j)).comp (antiDeriv p r b j)

private theorem mixedLaplacian_apply (p r : ℕ) (a b : Fin p) (P : MvPolynomial _ ℂ) :
    mixedLaplacian p r a b P = ∑ j : Fin r,
      (MvPolynomial.pderiv (Sum.inl (a, j))) ((MvPolynomial.pderiv (Sum.inr (b, j))) P) := by
  simp [mixedLaplacian, holoDeriv, antiDeriv]

private theorem gramMultiplier_apply (p r : ℕ) (a b : Fin p) (P : MvPolynomial _ ℂ) :
    gramMultiplier p r a b P = ∑ k : Fin r, holoVar p r a k * antiVar p r b k * P := by
  simp [gramMultiplier, gramPoly, Finset.sum_mul]

private theorem holoEuler_apply (p r : ℕ) (a b : Fin p) (P : MvPolynomial _ ℂ) :
    holoEuler p r a b P = ∑ j : Fin r, holoVar p r a j * (MvPolynomial.pderiv (Sum.inl (b, j))) P :=
  by simp [holoEuler, holoDeriv]

private theorem antiEuler_apply (p r : ℕ) (a b : Fin p) (P : MvPolynomial _ ℂ) :
    antiEuler p r a b P = ∑ j : Fin r, antiVar p r a j * (MvPolynomial.pderiv (Sum.inr (b, j))) P :=
  by simp [antiEuler, antiDeriv]

private theorem pderiv_X_eq {σ : Type*} [DecidableEq σ] (v u : σ) :
    (MvPolynomial.pderiv v) (MvPolynomial.X u : MvPolynomial σ ℂ) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h
    simp
  · simp [MvPolynomial.pderiv_X_of_ne h, h]

private theorem pderiv_X_mul_X {σ : Type*} [DecidableEq σ] (v u₁ u₂ : σ) :
    (MvPolynomial.pderiv v) (MvPolynomial.X u₁ * MvPolynomial.X u₂ : MvPolynomial σ ℂ) =
      (if u₁ = v then MvPolynomial.X u₂ else 0) + (if u₂ = v then MvPolynomial.X u₁ else 0) := by
  rw [Derivation.leibniz, pderiv_X_eq, pderiv_X_eq]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  abel

private theorem pderiv_mul_X_apply {σ : Type*} [DecidableEq σ] (v u : σ) (P : MvPolynomial σ ℂ) :
    (MvPolynomial.pderiv v) (MvPolynomial.X u * P) =
      MvPolynomial.X u * (MvPolynomial.pderiv v) P + (if u = v then P else 0) := by
  rw [Derivation.leibniz, pderiv_X_eq]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Every Gram polynomial $M_{a, b}$ lies in $\mathcal{P}_{1, 1}$ and shifts bidegrees. -/
theorem gramMultiplier_maps_bihomog {p r d₁ d₂ : ℕ} (a b : Fin p)
    {P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ} (hP : P ∈ bihomogSpace p r d₁ d₂) :
    gramPoly p r a b ∈ bihomogSpace p r 1 1 ∧
      gramMultiplier p r a b P ∈ bihomogSpace p r (d₁ + 1) (d₂ + 1) := by
  have hg : gramPoly p r a b ∈ bihomogSpace p r 1 1 := Submodule.sum_mem _ (fun j _ => by
    have hc := coord_mem_bihomog p r a b j
    simpa using bihomogSpace_mul_mem hc.1 hc.2)
  have hmul := bihomogSpace_mul_mem hg hP
  rw [Nat.add_comm 1 d₁, Nat.add_comm 1 d₂] at hmul
  exact ⟨hg, hmul⟩

/-- `mixedLaplacian` lowers bidegree by $(1, 1)$ and annihilates pure $Z$- or $W$-polynomials. -/
theorem mixedLaplacian_bihomog_and_pure {p r d₁ d₂ : ℕ} (a b : Fin p)
    {P Q R : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ}
    (hP : P ∈ bihomogSpace p r (d₁ + 1) (d₂ + 1))
    (hQ : Q ∈ bihomogSpace p r d₁ 0) (hR : R ∈ bihomogSpace p r 0 d₂) :
    mixedLaplacian p r a b P ∈ bihomogSpace p r d₁ d₂ ∧
      mixedLaplacian p r a b Q = 0 ∧ mixedLaplacian p r a b R = 0 := by
  refine ⟨fun m hm => ?_, ?_, ?_⟩
  · have hc := MvPolynomial.mem_support_iff.mp hm
    rw [mixedLaplacian_apply, MvPolynomial.coeff_sum] at hc
    obtain ⟨j, _, hcj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    simp only [MvPolynomial.coeff_pderiv] at hcj
    have hne :
        P.coeff (m + Finsupp.single (Sum.inl (a, j)) 1 + Finsupp.single (Sum.inr (b, j)) 1) ≠ 0 :=
      fun h0 => by simp [h0] at hcj
    have hd := hP _ (MvPolynomial.mem_support_iff.mpr hne)
    rw [(bidegree_add_and_row_sum _ _).1, (bidegree_add_and_row_sum m _).1,
      (bidegree_add_and_row_sum _ _).2.1, (bidegree_add_and_row_sum m _).2.1,
      (single_bideg (a, j)).1.1, (single_bideg (b, j)).2.1,
      (single_bideg (a, j)).1.2, (single_bideg (b, j)).2.2] at hd
    exact ⟨by omega, by omega⟩
  · rw [mixedLaplacian_apply]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    suffices h0 : (MvPolynomial.pderiv (Sum.inr (b, j))) Q = 0 by rw [h0, map_zero]
    refine MvPolynomial.ext _ _ (fun m => ?_)
    change ((MvPolynomial.pderiv (Sum.inr (b, j))) Q).coeff m = 0
    rw [MvPolynomial.coeff_pderiv]
    by_cases hc : Q.coeff (m + Finsupp.single (Sum.inr (b, j)) 1) = 0
    · simp [hc]
    · have hd := (hQ _ (MvPolynomial.mem_support_iff.mpr hc)).2
      rw [(bidegree_add_and_row_sum _ _).2.1, (single_bideg (b, j)).2.2] at hd
      omega
  · refine MvPolynomial.ext _ _ (fun m => ?_)
    change (mixedLaplacian p r a b R).coeff m = 0
    rw [mixedLaplacian_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    simp only [MvPolynomial.coeff_pderiv]
    by_cases hc :
        R.coeff (m + Finsupp.single (Sum.inl (a, j)) 1 + Finsupp.single (Sum.inr (b, j)) 1) = 0
    · simp [hc]
    · have hd := (hR _ (MvPolynomial.mem_support_iff.mpr hc)).1
      rw [(bidegree_add_and_row_sum _ _).1, (bidegree_add_and_row_sum m _).1,
        (single_bideg (a, j)).1.1, (single_bideg (b, j)).2.1] at hd
      omega

/-- **Kashiwara–Vergne Oscillator Commutator Theorem** for $[\Delta_{a, b}, M_{c, d}]$. -/
theorem comm_mixedLaplacian_gram (p r : ℕ) (a b c d : Fin p)
    (P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    ((mixedLaplacian p r a b).comp (gramMultiplier p r c d) -
        (gramMultiplier p r c d).comp (mixedLaplacian p r a b)) P =
      (if a = c ∧ b = d then (r : ℂ) • P else 0) +
        (if a = c then antiEuler p r d b P else 0) +
        (if b = d then holoEuler p r c a P else 0) := by
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    gramMultiplier_apply, mixedLaplacian_apply, gramMultiplier_apply, mixedLaplacian_apply]
  simp only [map_sum]
  have hstep : ∀ j k : Fin r,
      (MvPolynomial.pderiv (Sum.inl (a, j)))
        ((MvPolynomial.pderiv (Sum.inr (b, j))) (holoVar p r c k * antiVar p r d k * P)) =
      holoVar p r c k * antiVar p r d k *
        (MvPolynomial.pderiv (Sum.inl (a, j))) ((MvPolynomial.pderiv (Sum.inr (b, j))) P) +
      (if (c, k) = (a, j) ∧ (d, k) = (b, j) then P else 0) +
      (if (c, k) = (a, j) then antiVar p r d k * (MvPolynomial.pderiv (Sum.inr (b, j))) P else 0) +
      (if (d, k) = (b, j) then holoVar p r c k * (MvPolynomial.pderiv (Sum.inl (a, j))) P else 0) :=
    fun j k => by
      unfold holoVar antiVar
      have h_in : (MvPolynomial.pderiv (Sum.inr (b, j)))
          (MvPolynomial.X (Sum.inl (c, k)) * MvPolynomial.X (Sum.inr (d, k)) * P) =
          MvPolynomial.X (Sum.inl (c, k)) *
            (MvPolynomial.X (Sum.inr (d, k)) * (MvPolynomial.pderiv (Sum.inr (b, j))) P +
              if (d, k) = (b, j) then P else 0) := by
        rw [mul_assoc, pderiv_mul_X_apply]
        simp only [reduceCtorEq, ite_false, add_zero]
        rw [pderiv_mul_X_apply]
        simp only [Sum.inr.injEq]
      rw [h_in, mul_add, map_add, pderiv_mul_X_apply, pderiv_mul_X_apply]
      simp only [Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
      by_cases h2 : (d, k) = (b, j)
      · simp only [h2, ite_true, and_true]
        rw [pderiv_mul_X_apply]
        simp only [Sum.inl.injEq]
        by_cases h1 : (c, k) = (a, j)
        · simp only [h1, ite_true]
          ring
        · simp only [h1, ite_false]
          ring
      · simp only [h2, ite_false, and_false, mul_zero, map_zero, add_zero]
        ring
  simp_rw [hstep, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j k => holoVar p r c k * antiVar p r d k *
      (MvPolynomial.pderiv (Sum.inl (a, j))) ((MvPolynomial.pderiv (Sum.inr (b, j))) P))]
  simp_rw [← Finset.mul_sum]
  have hp2 : ∀ (u v : Fin p)
      (f : Fin r → Fin r → MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ),
      (∑ x : Fin r, ∑ y : Fin r, if (v, y) = (u, x) then f x y else 0) =
        if u = v then ∑ x : Fin r, f x x else 0 := fun u v f => by
    simp_rw [Prod.mk.injEq, ite_and]
    by_cases huv : v = u
    · simp [huv, eq_comm]
    · simp [huv, Ne.symm huv]
  have hs1 : (∑ x : Fin r, ∑ y : Fin r, if (c, y) = (a, x) ∧ (d, y) = (b, x) then P else 0) =
      if a = c ∧ b = d then (r : ℂ) • P else 0 := by
    simp_rw [show ∀ x y : Fin r, ((c, y) = (a, x) ∧ (d, y) = (b, x)) ↔ (a = c ∧ b = d) ∧ y = x from
      fun _ _ => by
        simp only [Prod.mk.injEq]
        tauto]
    by_cases hab : a = c ∧ b = d
    · simp [hab, Nat.cast_smul_eq_nsmul]
    · simp [hab]
  rw [hs1, hp2 a c, hp2 b d, ← antiEuler_apply, ← holoEuler_apply]
  abel

private theorem var_pderiv_monomial {σ : Type*} (v : σ) (m : σ →₀ ℕ) (c : ℂ) :
    MvPolynomial.X v * (MvPolynomial.pderiv v) (MvPolynomial.monomial m c) =
      (m v : ℂ) • MvPolynomial.monomial m c := by
  classical
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  by_cases hmv : m v = 0
  · simp [hmv]
  · rw [show Finsupp.single v 1 + (m - Finsupp.single v 1) = m from Finsupp.ext (fun u => by
      change (Finsupp.single v 1) u + (m u - (Finsupp.single v 1) u) = m u
      by_cases huv : u = v
      · subst huv
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne huv]
        omega)]
    exact MvPolynomial.ext _ _ (fun _ => by simp [MvPolynomial.coeff_monomial, mul_comm])

private theorem euler_monomial {p r : ℕ} (a : Fin p)
    (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) (c : ℂ) :
    holoEuler p r a a (MvPolynomial.monomial m c) =
        (rowHoloDeg a m : ℂ) • MvPolynomial.monomial m c ∧
      antiEuler p r a a (MvPolynomial.monomial m c) =
        (rowAntiDeg a m : ℂ) • MvPolynomial.monomial m c :=
  ⟨by
    rw [holoEuler_apply]
    unfold holoVar rowHoloDeg
    simp_rw [var_pderiv_monomial, ← Finset.sum_smul, Nat.cast_sum],
   by
    rw [antiEuler_apply]
    unfold antiVar rowAntiDeg
    simp_rw [var_pderiv_monomial, ← Finset.sum_smul, Nat.cast_sum]⟩

/-- Diagonal Euler and $\mathfrak{sl}(2)$ commutator eigenvalues on monomials and non-vanishing. -/
theorem diag_comm_eigenvalue_and_ne_zero {p r : ℕ} (hr : 1 ≤ r) (a : Fin p)
    (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) (c : ℂ)
    {P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ} (hP : P ≠ 0) :
    holoEuler p r a a (MvPolynomial.monomial m c) =
        (rowHoloDeg a m : ℂ) • MvPolynomial.monomial m c ∧
      antiEuler p r a a (MvPolynomial.monomial m c) =
        (rowAntiDeg a m : ℂ) • MvPolynomial.monomial m c ∧
      ((mixedLaplacian p r a a).comp (gramMultiplier p r a a) -
          (gramMultiplier p r a a).comp (mixedLaplacian p r a a)) (MvPolynomial.monomial m c) =
        ((r + rowHoloDeg a m + rowAntiDeg a m : ℕ) : ℂ) • MvPolynomial.monomial m c ∧
      ((mixedLaplacian p r a a).comp (gramMultiplier p r a a) -
          (gramMultiplier p r a a).comp (mixedLaplacian p r a a)) P ≠ 0 := by
  have hC : ∀ n (z : ℂ), ((mixedLaplacian p r a a).comp (gramMultiplier p r a a) -
        (gramMultiplier p r a a).comp (mixedLaplacian p r a a)) (MvPolynomial.monomial n z) =
      ((r + rowHoloDeg a n + rowAntiDeg a n : ℕ) : ℂ) • MvPolynomial.monomial n z := fun n z => by
    rw [comm_mixedLaplacian_gram]
    simp only [and_self, ite_true, (euler_monomial a n z).1, (euler_monomial a n z).2]
    push_cast
    module
  refine ⟨(euler_monomial a m c).1, (euler_monomial a m c).2, hC m c, fun hzero => ?_⟩
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP
  have hcoeff : (((mixedLaplacian p r a a).comp (gramMultiplier p r a a) -
      (gramMultiplier p r a a).comp (mixedLaplacian p r a a)) P).coeff m₀ = 0 := by
    rw [hzero]
    rfl
  conv_lhs at hcoeff => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  simp_rw [hC] at hcoeff
  rw [Finset.sum_eq_single m₀] at hcoeff
  · simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      ite_true, smul_eq_mul] at hcoeff
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (MvPolynomial.mem_support_iff.mp hm₀) hcoeff
  · exact fun _ _ hne => by simp [MvPolynomial.coeff_monomial, hne]
  · exact fun hnot => False.elim (hnot hm₀)

/-! ### Joint pluriharmonic kernel, traceless bilinear forms, and trace sharpness -/

/-- Joint pluriharmonic subspace $\mathcal{H}(\mathrm{U}(p), \mathrm{U}(r, r))$. -/
def jointHarmonic (p r : ℕ) :
    Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) where
  carrier := {P | ∀ a b : Fin p, mixedLaplacian p r a b P = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {P Q} hP hQ a b => by rw [map_add, hP a b, hQ a b, add_zero]
  smul_mem' := fun c {P} hP a b => by rw [map_smul, hP a b, smul_zero]

/-- Bi-homogeneous joint pluriharmonic subspace $\mathcal{H}_{d_1, d_2}$. -/
def bihomogHarmonic (p r d₁ d₂ : ℕ) :
    Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :=
  bihomogSpace p r d₁ d₂ ⊓ jointHarmonic p r

/-- Bi-homogeneous joint pluriharmonic space $\mathcal{H}_{d_1, d_2}$ is finite-dimensional. -/
scoped instance instFiniteHarmonic (p r d₁ d₂ : ℕ) :
    FiniteDimensional ℂ (bihomogHarmonic p r d₁ d₂) :=
  Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : bihomogHarmonic p r d₁ d₂ ≤ bihomogSpace p r d₁ d₂))
    (Submodule.inclusion_injective inf_le_left)

private theorem mem_jointHarmonic_iff {p r : ℕ}
    {P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ} :
    P ∈ jointHarmonic p r ↔ ∀ a b : Fin p, mixedLaplacian p r a b P = 0 := Iff.rfl

/-- Mixed bilinear polynomial $\sum_{j = 1}^r c_j z_{a, j} w_{b, j}$. -/
def mixedBilinear (p r : ℕ) (a b : Fin p) (c : Fin r → ℂ) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ j : Fin r, c j • (holoVar p r a j * antiVar p r b j)

private theorem gramPoly_eq_mixedBilinear (p r : ℕ) (a b : Fin p) :
    gramPoly p r a b = mixedBilinear p r a b (fun _ => 1) := by simp [gramPoly, mixedBilinear]

/-- Mixed Laplacian action on `mixedBilinear` and traceless pluriharmonic characterization. -/
theorem mixedBilinear_laplacian_and_ker_iff (p r : ℕ) (u v a b : Fin p) (c : Fin r → ℂ) :
    mixedLaplacian p r u v (mixedBilinear p r a b c) =
        (if u = a ∧ v = b then MvPolynomial.C (∑ j : Fin r, c j) else 0) ∧
      (mixedBilinear p r a b c ∈ jointHarmonic p r ↔ ∑ j : Fin r, c j = 0) := by
  have hact : ∀ x y : Fin p, mixedLaplacian p r x y (mixedBilinear p r a b c) =
      if x = a ∧ y = b then MvPolynomial.C (∑ j : Fin r, c j) else 0 := by
    intro x y
    rw [mixedLaplacian_apply]
    unfold mixedBilinear
    simp only [map_sum]
    have hterm : ∀ j k : Fin r, (MvPolynomial.pderiv (Sum.inl (x, j)))
        ((MvPolynomial.pderiv (Sum.inr (y, j))) (c k • (holoVar p r a k * antiVar p r b k))) =
        if x = a ∧ y = b ∧ j = k then MvPolynomial.C (c k) else 0 := by
      intro j k
      rw [Derivation.map_smul, Derivation.map_smul]
      unfold holoVar antiVar
      rw [pderiv_X_mul_X]
      simp only [reduceCtorEq, ite_false, zero_add]
      rw [apply_ite (MvPolynomial.pderiv (Sum.inl (x, j))), pderiv_X_eq, map_zero]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
      by_cases h : x = a ∧ y = b ∧ j = k
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp [Algebra.smul_def]
      · by_cases hvb : b = y ∧ k = j
        · rcases hvb with ⟨rfl, rfl⟩
          have hax : a ≠ x := fun hax => h ⟨hax.symm, rfl, rfl⟩
          simp [hax, Ne.symm hax]
        · simp [h, hvb]
    simp_rw [hterm]
    by_cases hxy : x = a ∧ y = b
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [true_and, and_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← map_sum]
    · have hnot : ∀ j k : Fin r, ¬ (x = a ∧ y = b ∧ j = k) := fun _ _ h3 => hxy ⟨h3.1, h3.2.1⟩
      simp [hxy, hnot]
  refine ⟨hact u v, ?_⟩
  rw [mem_jointHarmonic_iff]
  refine ⟨fun h => ?_, fun hsum x y => by rw [hact x y, hsum, map_zero, ite_self]⟩
  have hab := h a b
  rw [hact a b] at hab
  simpa using congrArg (fun P => P.coeff 0) hab

/-- Canonical root-difference weight vector $(1, -1, 0, \dots, 0)$ for $2 \le r$. -/
def rootWeights (r : ℕ) : Fin r → ℂ :=
  fun j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0

private def rootEval {p r : ℕ} (hr : 2 ≤ r) (ab : Fin p × Fin p) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun u =>
    if u = Sum.inl (ab.1, ⟨0, by omega⟩) ∨ u = Sum.inr (ab.2, ⟨0, by omega⟩) then 1 else 0)

private theorem rootEval_mixedBilinear {p r : ℕ} (hr : 2 ≤ r) (ab x : Fin p × Fin p) :
    rootEval hr ab (mixedBilinear p r x.1 x.2 (rootWeights r)) = if x = ab then 1 else 0 := by
  let j₀ : Fin r := ⟨0, by omega⟩
  unfold rootEval mixedBilinear holoVar antiVar
  rw [map_sum]
  by_cases hx : x = ab
  · subst hx
    rw [Finset.sum_eq_single j₀]
    · simp [rootWeights, j₀]
    · exact fun j _ hjne => by simp [j₀, hjne]
    · exact fun h => False.elim (h (Finset.mem_univ j₀))
  · simp only [hx, ite_false]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases h1 : x.1 = ab.1 ∧ j = j₀
    · have hx2 : x.2 ≠ ab.2 := fun h => hx (Prod.ext h1.1 h)
      simp [j₀, h1, hx2]
    · simp [j₀, h1]

/-- For $2 \le r$, `rootWeights r` defines a nonzero bidegree-$(1, 1)$ joint pluriharmonic form. -/
theorem rootWeights_pluriharmonic {p r : ℕ} (hr : 2 ≤ r) (a b : Fin p) :
    (∑ j : Fin r, rootWeights r j = 0) ∧
      mixedBilinear p r a b (rootWeights r) ≠ 0 ∧
      mixedBilinear p r a b (rootWeights r) ∈ bihomogHarmonic p r 1 1 := by
  let j₀ : Fin r := ⟨0, by omega⟩
  let j₁ : Fin r := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := fun heq => by simpa [j₀, j₁] using congrArg Fin.val heq
  have hsum : ∑ j : Fin r, rootWeights r j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩),
      Finset.sum_eq_zero (fun x hx => by
        have hv0 : x.val ≠ 0 :=
          fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        have hv1 : x.val ≠ 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        simp [rootWeights, hv0, hv1])]
    simp [rootWeights, j₀, j₁]
  refine ⟨hsum, fun h0 => ?_,
    Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (by
      have hc := coord_mem_bihomog p r a b j
      simpa using bihomogSpace_mul_mem hc.1 hc.2)),
    (mixedBilinear_laplacian_and_ker_iff p r a b a b _).2.mpr hsum⟩
  have hev := congrArg (rootEval hr (a, b)) h0
  simp [rootEval_mixedBilinear hr (a, b) (a, b)] at hev

/-- Non-pluriharmonic sharpness of `gramPoly`: $\Delta_{a, b}(M_{a, b}) = r \ne 0$ for $1 \le r$. -/
theorem gramPoly_laplacian_and_sharpness {p r : ℕ} (hr : 1 ≤ r) (a b : Fin p) :
    mixedLaplacian p r a b (gramPoly p r a b) = MvPolynomial.C (r : ℂ) ∧
      gramPoly p r a b ∉ jointHarmonic p r := by
  refine ⟨?_, ?_⟩
  · rw [gramPoly_eq_mixedBilinear, (mixedBilinear_laplacian_and_ker_iff p r a b a b _).1]
    simp
  · rw [gramPoly_eq_mixedBilinear, (mixedBilinear_laplacian_and_ker_iff p r a b a b _).2]
    simp [Nat.cast_ne_zero.mpr (by omega : r ≠ 0)]

/-! ### Fock–Fischer inner product and orthogonal direct-sum decomposition -/

/-- Multi-index factorial weight $\prod_{v} (m(v))!$ normalizing the Fock–Fischer inner product. -/
def fockWeight {p r : ℕ} (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) : ℕ :=
  ∏ v : Fin p × Fin r ⊕ Fin p × Fin r, Nat.factorial (m v)

/-- The zero multi-index has Fock–Fischer factorial weight $1$. -/
@[scoped simp]
theorem fockWeight_zero (p r : ℕ) :
    fockWeight (0 : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) = 1 := by simp [fockWeight]

private theorem fockWeight_add_single {p r : ℕ}
    (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) (v : Fin p × Fin r ⊕ Fin p × Fin r) :
    fockWeight (m + Finsupp.single v (1 : ℕ)) = (m v + 1) * fockWeight m := by
  unfold fockWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ (fun u => Nat.factorial (m u)) (Finset.mem_univ v)]
  have hv : (m + Finsupp.single v (1 : ℕ)) v = m v + 1 := by simp
  have hrest : ∏ x ∈ Finset.univ.erase v, Nat.factorial ((m + Finsupp.single v (1 : ℕ)) x) =
      ∏ x ∈ Finset.univ.erase v, Nat.factorial (m x) :=
    Finset.prod_congr rfl (fun x hx => by simp [(Finset.ne_of_mem_erase hx).symm])
  rw [hv, Nat.factorial_succ, hrest]
  ring

/-- The positive-definite Hermitian Fock–Fischer inner product. -/
def fockInner {p r : ℕ} (P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) : ℂ :=
  ∑ m ∈ P.support, star (P.coeff m) * Q.coeff m * (fockWeight m : ℂ)

/-- Left zero law for `fockInner`. -/
@[scoped simp]
theorem fockInner_zero_left {p r : ℕ} (Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner 0 Q = 0 := by simp [fockInner]

/-- Right zero law for `fockInner`. -/
@[scoped simp]
theorem fockInner_zero_right {p r : ℕ} (P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner P 0 = 0 := by simp [fockInner]

private theorem fockInner_eq_sum_of_subset {p r : ℕ} (P Q : MvPolynomial _ ℂ)
    {S : Finset ((Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ)} (hS : P.support ⊆ S) :
    fockInner P Q = ∑ m ∈ S, star (P.coeff m) * Q.coeff m * (fockWeight m : ℂ) :=
  Finset.sum_subset hS (fun _ _ hmP => by simp [MvPolynomial.notMem_support_iff.mp hmP])

/-- Additivity and Hermitian conjugate symmetry of `fockInner`. -/
theorem fockInner_add_and_symm {p r : ℕ}
    (P P₁ P₂ Q Q₁ Q₂ : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner (P₁ + P₂) Q = fockInner P₁ Q + fockInner P₂ Q ∧
      fockInner P (Q₁ + Q₂) = fockInner P Q₁ + fockInner P Q₂ ∧
      star (fockInner P Q) = fockInner Q P := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fockInner_eq_sum_of_subset (P₁ + P₂) Q
        (S := (P₁ + P₂).support ∪ (P₁.support ∪ P₂.support)) Finset.subset_union_left,
      fockInner_eq_sum_of_subset P₁ Q (Finset.subset_union_left.trans Finset.subset_union_right),
      fockInner_eq_sum_of_subset P₂ Q (Finset.subset_union_right.trans Finset.subset_union_right),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by
      rw [show (P₁ + P₂).coeff m = P₁.coeff m + P₂.coeff m from rfl, star_add]
      ring)
  · unfold fockInner
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by
      rw [show (Q₁ + Q₂).coeff m = Q₁.coeff m + Q₂.coeff m from rfl]
      ring)
  · rw [fockInner_eq_sum_of_subset P Q (S := P.support ∪ Q.support) Finset.subset_union_left,
      fockInner_eq_sum_of_subset Q P Finset.subset_union_right, star_sum]
    exact Finset.sum_congr rfl (fun m _ => by
      rw [star_mul, star_mul, star_star, show star (fockWeight m : ℂ) = (fockWeight m : ℂ) by simp]
      ring)

/-- Conjugate-linear left and complex-linear right scalar laws for `fockInner`. -/
theorem fockInner_smul_laws {p r : ℕ} (c : ℂ)
    (P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner (c • P) Q = star c * fockInner P Q ∧
      fockInner P (c • Q) = c * fockInner P Q := by
  refine ⟨?_, ?_⟩
  · rw [fockInner_eq_sum_of_subset (c • P) Q (S := (c • P).support ∪ P.support)
        Finset.subset_union_left,
      fockInner_eq_sum_of_subset P Q Finset.subset_union_right, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, star_mul]
      ring)
  · unfold fockInner
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      ring)

private theorem fockInner_sum_left {p r : ℕ} {ι : Type}
    (f : ι → MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ)
    (Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) (s : Finset ι) :
    fockInner (∑ i ∈ s, f i) Q = ∑ i ∈ s, fockInner (f i) Q := by
  classical
  exact Finset.cons_induction (by simp) (fun i s _ ih => by
    rw [Finset.sum_cons, Finset.sum_cons, (fockInner_add_and_symm 0 (f i) _ Q 0 0).1, ih]) s

private theorem fockInner_sum_right {p r : ℕ} {ι : Type}
    (f : ι → MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ)
    (P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) (s : Finset ι) :
    fockInner P (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner P (f i) := by
  classical
  exact Finset.cons_induction (by simp) (fun i s _ ih => by
    rw [Finset.sum_cons, Finset.sum_cons, (fockInner_add_and_symm P 0 0 0 (f i) _).2.1, ih]) s

private theorem fock_term_real {p r : ℕ} (c : ℂ) (m : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) :
    star c * c * (fockWeight m : ℂ) = ((‖c‖ ^ 2 * (fockWeight m : ℝ) : ℝ) : ℂ) := by
  have h1 : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [h1, show ((fockWeight m : ℕ) : ℂ) = ((fockWeight m : ℝ) : ℂ) by norm_cast,
    Complex.ofReal_mul]

/-- Strict positivity and definiteness of the Fock–Fischer inner product. -/
theorem fockInner_pos_def {p r : ℕ} (P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    0 ≤ (fockInner P P).re ∧ (fockInner P P).im = 0 ∧
      (P ≠ 0 → 0 < (fockInner P P).re) ∧ (fockInner P P = 0 ↔ P = 0) := by
  have hnn : ∀ m, 0 ≤ (star (P.coeff m) * P.coeff m * (fockWeight m : ℂ)).re := fun m => by
    rw [fock_term_real, Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hpos : P ≠ 0 → 0 < (fockInner P P).re := fun hP => by
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP
    unfold fockInner
    rw [Complex.re_sum]
    refine Finset.sum_pos' (fun m _ => hnn m) ⟨m₀, hm₀, ?_⟩
    rw [fock_term_real, Complex.ofReal_re]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hm₀)))
      (by exact_mod_cast Finset.prod_pos (fun v _ => Nat.factorial_pos (m₀ v)))
  have hnonneg : 0 ≤ (fockInner P P).re := by
    unfold fockInner
    rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun m _ => hnn m)
  refine ⟨hnonneg, ?_, hpos, ⟨fun h0 => by_contra fun hP => ?_, fun hP => by simp [hP]⟩⟩
  · unfold fockInner
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero (fun m _ => by rw [fock_term_real, Complex.ofReal_im])
  · have hp := hpos hP
    rw [h0, Complex.zero_re] at hp
    exact lt_irrefl 0 hp

/-- Bi-homogeneous spaces of distinct bidegrees are orthogonal under `fockInner`. -/
theorem fockInner_bihomog_orthog {p r d₁ d₂ e₁ e₂ : ℕ} (hne : (d₁, d₂) ≠ (e₁, e₂))
    {P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ}
    (hP : P ∈ bihomogSpace p r d₁ d₂) (hQ : Q ∈ bihomogSpace p r e₁ e₂) :
    fockInner P Q = 0 := by
  unfold fockInner
  refine Finset.sum_eq_zero (fun m hmP => ?_)
  by_cases hmQ : m ∈ Q.support
  · exact False.elim (hne (Prod.ext ((hP m hmP).1.symm.trans (hQ m hmQ).1)
      ((hP m hmP).2.symm.trans (hQ m hmQ).2)))
  · simp [MvPolynomial.notMem_support_iff.mp hmQ]

private theorem fockInner_pderiv_adj {p r : ℕ} (v : Fin p × Fin r ⊕ Fin p × Fin r)
    (P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner ((MvPolynomial.pderiv v) P) Q = fockInner P (MvPolynomial.X v * Q) := by
  have hmon : ∀ (m₁ m₂ : (Fin p × Fin r ⊕ Fin p × Fin r) →₀ ℕ) (c₁ c₂ : ℂ),
      fockInner (MvPolynomial.monomial m₁ c₁) (MvPolynomial.monomial m₂ c₂) =
        if m₁ = m₂ then star c₁ * c₂ * (fockWeight m₁ : ℂ) else 0 := fun m₁ m₂ c₁ c₂ => by
    rw [fockInner_eq_sum_of_subset _ _ MvPolynomial.support_monomial_subset]
    simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_true]
    by_cases hm : m₁ = m₂
    · simp [hm]
    · simp [hm, Ne.symm hm]
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, (fockInner_add_and_symm 0 ((MvPolynomial.pderiv v) P₁)
        ((MvPolynomial.pderiv v) P₂) Q 0 0).1,
      (fockInner_add_and_symm 0 P₁ P₂ (MvPolynomial.X v * Q) 0 0).1, h₁, h₂]
  | monomial m₁ c₁ =>
    induction Q using MvPolynomial.induction_on' with
    | add Q₁ Q₂ hQ₁ hQ₂ =>
      rw [mul_add, (fockInner_add_and_symm ((MvPolynomial.pderiv v) (MvPolynomial.monomial m₁ c₁))
          0 0 0 Q₁ Q₂).2.1,
        (fockInner_add_and_symm (MvPolynomial.monomial m₁ c₁) 0 0 0
          (MvPolynomial.X v * Q₁) (MvPolynomial.X v * Q₂)).2.1, hQ₁, hQ₂]
    | monomial m₂ c₂ =>
      have hX : MvPolynomial.X v * MvPolynomial.monomial m₂ c₂ =
          MvPolynomial.monomial (m₂ + Finsupp.single v (1 : ℕ)) c₂ := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
      rw [MvPolynomial.pderiv_monomial, hX, hmon, hmon]
      by_cases hmv : m₁ v = 0
      · have hne : m₁ ≠ m₂ + Finsupp.single v (1 : ℕ) := fun heq => by
          simpa [hmv] using congrArg (fun f => f v) heq
        simp only [hmv, Nat.cast_zero, mul_zero, star_zero, zero_mul, ite_self, hne, ite_false]
      · by_cases hm : m₁ = m₂ + Finsupp.single v (1 : ℕ)
        · subst hm
          have hsub : m₂ + Finsupp.single v (1 : ℕ) - Finsupp.single v (1 : ℕ) = m₂ :=
            Finsupp.ext (fun _ => Nat.add_sub_cancel _ _)
          have hv : (m₂ + Finsupp.single v (1 : ℕ)) v = m₂ v + 1 := by simp
          simp only [hsub, ite_true, hv, fockWeight_add_single]
          push_cast
          simp only [star_mul, star_add, Complex.star_def, map_natCast, map_one]
          ring
        · have hsub_ne : m₁ - Finsupp.single v (1 : ℕ) ≠ m₂ := fun hsub => hm (Finsupp.ext (fun u =>
            by
              have hu : m₁ u - (Finsupp.single v (1 : ℕ)) u = m₂ u := congrArg (fun f => f u) hsub
              change m₁ u = m₂ u + (Finsupp.single v (1 : ℕ)) u
              by_cases huv : u = v
              · subst huv
                simp only [Finsupp.single_eq_same] at hu ⊢
                omega
              · rw [Finsupp.single_eq_of_ne huv] at hu ⊢
                omega))
          simp only [hsub_ne, hm, ite_false]

/-- **Fock–Fischer Adjointness Theorem**: $\langle \Delta_{a, b} P, Q \rangle_F =
\langle P, M_{a, b} Q \rangle_F$. -/
theorem fockInner_mixedLaplacian_adj (p r : ℕ) (a b : Fin p)
    (P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner (mixedLaplacian p r a b P) Q = fockInner P (gramMultiplier p r a b Q) := by
  rw [mixedLaplacian_apply, gramMultiplier_apply, fockInner_sum_left, fockInner_sum_right]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [fockInner_pderiv_adj, fockInner_pderiv_adj]
  unfold holoVar antiVar
  exact congrArg (fockInner P) (by ring)

private theorem exists_fock_orthog_split_aux {p r : ℕ} :
    ∀ n : ℕ, ∀ (W : Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ))
      [FiniteDimensional ℂ W], Module.finrank ℂ W = n →
      ∀ v : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ,
        ∃ w ∈ W, ∃ h : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ,
          v = w + h ∧ ∀ u ∈ W, fockInner u h = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hn v
    by_cases hW : W = ⊥
    · refine ⟨0, W.zero_mem, v, by simp, fun u hu => ?_⟩
      rw [hW, Submodule.mem_bot] at hu
      simp [hu]
    · obtain ⟨e, heW, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hee : fockInner e e ≠ 0 := mt (fockInner_pos_def e).2.2.2.mp he0
      have horth_sub : ∀ y : MvPolynomial _ ℂ,
          fockInner e (y - (fockInner e y / fockInner e e) • e) = 0 := fun y => by
        rw [show y - (fockInner e y / fockInner e e) • e =
            y + (-(fockInner e y / fockInner e e)) • e by module,
          (fockInner_add_and_symm e 0 0 0 y _).2.1, (fockInner_smul_laws _ e e).2]
        field_simp [hee]
        ring
      let φ : W →ₗ[ℂ] ℂ :=
        { toFun := fun x => fockInner e x.val
          map_add' := fun x y => (fockInner_add_and_symm e 0 0 0 x.val y.val).2.1
          map_smul' := fun c x => by simpa using (fockInner_smul_laws c e x.val).2 }
      let W' := (LinearMap.ker φ).map W.subtype
      have hfd' : FiniteDimensional ℂ W' := Module.Finite.of_injective
        (Submodule.inclusion (Submodule.map_subtype_le W (LinearMap.ker φ)))
        (Submodule.inclusion_injective (Submodule.map_subtype_le W (LinearMap.ker φ)))
      have hfr_lt : Module.finrank ℂ W' < n := by
        rw [← hn, ← LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker φ))]
        exact Submodule.finrank_lt (fun htop =>
          hee (show (⟨e, heW⟩ : W) ∈ LinearMap.ker φ from htop.symm ▸ Submodule.mem_top))
      let c₀ := fockInner e v / fockInner e e
      obtain ⟨w', ⟨⟨w₀, hw₀W⟩, hker_w, rfl⟩, h, hv₁_eq, hh_orth'⟩ :=
        ih _ hfr_lt W' rfl (v - c₀ • e)
      dsimp at hv₁_eq
      have heh : fockInner e h = 0 := by
        have h0 := horth_sub v
        rw [show v - (fockInner e v / fockInner e e) • e = w₀ + h from hv₁_eq,
          (fockInner_add_and_symm e 0 0 0 w₀ h).2.1, show fockInner e w₀ = 0 from hker_w,
          zero_add] at h0
        exact h0
      refine ⟨c₀ • e + w₀, W.add_mem (W.smul_mem c₀ heW) hw₀W, h,
        by linear_combination hv₁_eq, fun u huW => ?_⟩
      let cu := fockInner e u / fockInner e e
      have hu'W' : u - cu • e ∈ W' :=
        ⟨⟨u - cu • e, W.sub_mem huW (W.smul_mem cu heW)⟩, horth_sub u, rfl⟩
      rw [show u = cu • e + (u - cu • e) by abel, (fockInner_add_and_symm 0 _ _ h 0 0).1,
        (fockInner_smul_laws cu e h).1, heh, hh_orth' _ hu'W']
      ring

private theorem fock_bihomog_le_sup {p r : ℕ} {ι : Type}
    (gen : ι → MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ)
    (lap : ι → MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ)
    (hgen : ∀ i, gen i ∈ bihomogSpace p r 1 1)
    (hlap_bi : ∀ i d₁ d₂ {P},
      P ∈ bihomogSpace p r (d₁ + 1) (d₂ + 1) → lap i P ∈ bihomogSpace p r d₁ d₂)
    (hlap_h0 : ∀ i d {P}, P ∈ bihomogSpace p r d 0 → lap i P = 0)
    (hlap_a0 : ∀ i d {P}, P ∈ bihomogSpace p r 0 d → lap i P = 0)
    (hadj : ∀ i P Q, fockInner (lap i P) Q = fockInner P (gen i * Q)) (d₁ d₂ : ℕ) :
    bihomogSpace p r d₁ d₂ ≤
      (bihomogSpace p r d₁ d₂ ⊓ (Ideal.span (Set.range gen)).restrictScalars ℂ) ⊔
        (bihomogSpace p r d₁ d₂ ⊓ ⨅ i, LinearMap.ker (lap i)) := by
  intro P hP
  let W := bihomogSpace p r d₁ d₂ ⊓ (Ideal.span (Set.range gen)).restrictScalars ℂ
  have hfd : FiniteDimensional ℂ W :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : W ≤ bihomogSpace p r d₁ d₂))
      (Submodule.inclusion_injective inf_le_left)
  obtain ⟨w, hwW, h, hP_eq, horth⟩ := exists_fock_orthog_split_aux (Module.finrank ℂ W) W rfl P
  have hh_bi : h ∈ bihomogSpace p r d₁ d₂ :=
    (eq_sub_of_add_eq' hP_eq.symm) ▸ (bihomogSpace p r d₁ d₂).sub_mem hP hwW.1
  have hh_ker : h ∈ ⨅ i, LinearMap.ker (lap i) := by
    rw [Submodule.mem_iInf]
    intro i
    rcases d₁ with _ | d₁'
    · exact hlap_a0 i d₂ hh_bi
    · rcases d₂ with _ | d₂'
      · exact hlap_h0 i (d₁' + 1) hh_bi
      · let Q := lap i h
        have hM_bi : gen i * Q ∈ bihomogSpace p r (d₁' + 1) (d₂' + 1) := by
          have hm := bihomogSpace_mul_mem (hgen i) (hlap_bi i d₁' d₂' hh_bi)
          rwa [Nat.add_comm 1 d₁', Nat.add_comm 1 d₂'] at hm
        have hQQ : fockInner Q Q = 0 := by
          change fockInner (lap i h) Q = 0
          rw [hadj i h Q, ← star_eq_zero, (fockInner_add_and_symm h 0 0 _ 0 0).2.2]
          exact horth _ ⟨hM_bi, Ideal.mul_mem_right Q _ (Ideal.subset_span ⟨i, rfl⟩)⟩
        exact (fockInner_pos_def Q).2.2.2.mp hQQ
  rw [hP_eq]
  exact Submodule.add_mem_sup hwW ⟨hh_bi, hh_ker⟩

/-- The $\mathbb{C}$-submodule $\mathcal{I}_+ \cdot \mathcal{P}$ generated by all $M_{a, b}$. -/
def gramIdeal (p r : ℕ) : Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :=
  (Ideal.span (Set.range (fun x : Fin p × Fin p => gramPoly p r x.1 x.2))).restrictScalars ℂ

/-- Bi-homogeneous slice $(\mathcal{I}_+ \cdot \mathcal{P})_{d_1, d_2}$ of the Gram ideal. -/
def bihomogGram (p r d₁ d₂ : ℕ) :
    Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :=
  bihomogSpace p r d₁ d₂ ⊓ gramIdeal p r

/-- Every bi-homogeneous slice of the Gram ideal is finite-dimensional over $\mathbb{C}$. -/
scoped instance instFiniteGram (p r d₁ d₂ : ℕ) :
    FiniteDimensional ℂ (bihomogGram p r d₁ d₂) :=
  Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : bihomogGram p r d₁ d₂ ≤ bihomogSpace p r d₁ d₂))
    (Submodule.inclusion_injective inf_le_left)

/-- Every element of `gramIdeal p r` is Fock–Fischer orthogonal to `jointHarmonic p r`. -/
theorem fockInner_gramIdeal_harmonic_eq_zero {p r : ℕ}
    {G H : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ}
    (hG : G ∈ gramIdeal p r) (hH : H ∈ jointHarmonic p r) :
    fockInner G H = 0 := by
  change G ∈ Ideal.span (Set.range (fun x : Fin p × Fin p => gramPoly p r x.1 x.2)) at hG
  suffices hgen : ∀ R : MvPolynomial _ ℂ, fockInner (R * G) H = 0 by simpa using hgen 1
  refine Submodule.span_induction (p := fun x _ => ∀ R, fockInner (R * x) H = 0) ?_
    (fun _ => by simp) (fun x y _ _ ihx ihy R => by
      rw [mul_add, (fockInner_add_and_symm 0 _ _ H 0 0).1, ihx R, ihy R, add_zero])
    (fun Q _ _ ihx R => by
      rw [smul_eq_mul, ← mul_assoc]
      exact ihx (R * Q)) hG
  rintro _ ⟨⟨a, b⟩, rfl⟩ R
  have hmul : R * gramPoly p r a b = gramMultiplier p r a b R := mul_comm R (gramPoly p r a b)
  rw [hmul, ← star_eq_zero, (fockInner_add_and_symm _ 0 0 H 0 0).2.2,
    ← fockInner_mixedLaplacian_adj, (mem_jointHarmonic_iff.mp hH) a b]
  simp

private theorem lap_bi {p r d₁ d₂ : ℕ} (a b : Fin p) {P : MvPolynomial _ ℂ}
    (hP : P ∈ bihomogSpace p r (d₁ + 1) (d₂ + 1)) :
    mixedLaplacian p r a b P ∈ bihomogSpace p r d₁ d₂ :=
  (mixedLaplacian_bihomog_and_pure a b hP (bihomogSpace p r d₁ 0).zero_mem
    (bihomogSpace p r 0 d₂).zero_mem).1

private theorem lap_h0 {p r d : ℕ} (a b : Fin p) {P : MvPolynomial _ ℂ}
    (hP : P ∈ bihomogSpace p r d 0) : mixedLaplacian p r a b P = 0 :=
  (mixedLaplacian_bihomog_and_pure a b (bihomogSpace p r (d + 1) 1).zero_mem hP
    (bihomogSpace p r 0 0).zero_mem).2.1

private theorem lap_a0 {p r d : ℕ} (a b : Fin p) {P : MvPolynomial _ ℂ}
    (hP : P ∈ bihomogSpace p r 0 d) : mixedLaplacian p r a b P = 0 :=
  (mixedLaplacian_bihomog_and_pure a b (bihomogSpace p r 1 (d + 1)).zero_mem
    (bihomogSpace p r 0 0).zero_mem hP).2.2

/-- **Kashiwara–Vergne Orthogonal Direct-Sum Decomposition** (Thm. 6.3 and Howe Thm. 2). -/
theorem orthog_decomp_gram_harmonic (p r d₁ d₂ : ℕ)
    [FiniteDimensional ℂ (bihomogGram p r d₁ d₂)]
    [FiniteDimensional ℂ (bihomogHarmonic p r d₁ d₂)] :
    bihomogGram p r d₁ d₂ ⊓ bihomogHarmonic p r d₁ d₂ = ⊥ ∧
      bihomogGram p r d₁ d₂ ⊔ bihomogHarmonic p r d₁ d₂ = bihomogSpace p r d₁ d₂ ∧
      Module.finrank ℂ (bihomogSpace p r d₁ d₂) =
        Module.finrank ℂ (bihomogGram p r d₁ d₂) + Module.finrank ℂ (bihomogHarmonic p r d₁ d₂) ∧
      IsCompl (gramIdeal p r) (jointHarmonic p r) := by
  have hle_sup :
      ∀ a b : ℕ, bihomogSpace p r a b ≤ bihomogGram p r a b ⊔ bihomogHarmonic p r a b := by
    intro a b
    have hsplit := fock_bihomog_le_sup (fun x : Fin p × Fin p => gramPoly p r x.1 x.2)
      (fun x => mixedLaplacian p r x.1 x.2)
      (fun x => (gramMultiplier_maps_bihomog x.1 x.2 (bihomogSpace p r 0 0).zero_mem).1)
      (fun x _ _ {_} hP => lap_bi x.1 x.2 hP) (fun x _ {_} hP => lap_h0 x.1 x.2 hP)
      (fun x _ {_} hP => lap_a0 x.1 x.2 hP)
      (fun x P Q => fockInner_mixedLaplacian_adj p r x.1 x.2 P Q) a b
    have hker : (⨅ x : Fin p × Fin p, LinearMap.ker (mixedLaplacian p r x.1 x.2)) =
        jointHarmonic p r := by
      ext P
      simp [Submodule.mem_iInf, Prod.forall, mem_jointHarmonic_iff]
    rwa [hker] at hsplit
  have hdisj : Disjoint (gramIdeal p r) (jointHarmonic p r) :=
    Submodule.disjoint_def.mpr (fun x hxG hxH =>
      (fockInner_pos_def x).2.2.2.mp (fockInner_gramIdeal_harmonic_eq_zero hxG hxH))
  have hinf : bihomogGram p r d₁ d₂ ⊓ bihomogHarmonic p r d₁ d₂ = ⊥ :=
    eq_bot_iff.mpr (fun _ hx => hdisj.le_bot ⟨hx.1.2, hx.2.2⟩)
  have hsup : bihomogGram p r d₁ d₂ ⊔ bihomogHarmonic p r d₁ d₂ = bihomogSpace p r d₁ d₂ :=
    le_antisymm (sup_le inf_le_left inf_le_left) (hle_sup d₁ d₂)
  have hfr : Module.finrank ℂ (bihomogSpace p r d₁ d₂) =
      Module.finrank ℂ (bihomogGram p r d₁ d₂) + Module.finrank ℂ (bihomogHarmonic p r d₁ d₂) := by
    have hadd :=
      Submodule.finrank_sup_add_finrank_inf_eq (bihomogGram p r d₁ d₂) (bihomogHarmonic p r d₁ d₂)
    rwa [hsup, hinf, finrank_bot, add_zero] at hadd
  refine ⟨hinf, hsup, hfr, ⟨hdisj, codisjoint_iff.mpr (eq_top_iff.mpr (fun P _ => ?_))⟩⟩
  rw [P.as_sum]
  refine Submodule.sum_mem _ (fun m _ => ?_)
  rcases Submodule.mem_sup.mp (hle_sup _ _ (monomial_mem_bihomog m (P.coeff m))) with
    ⟨_, hg, _, hh, heq⟩
  exact heq ▸ Submodule.add_mem_sup hg.2 hh.2

/-! ### Bidegree-$(1, 1)$ harmonic dimensions and radial trace invariant -/

/-- Linear independence of the $p^2$ Gram polynomials $M_{a, b}$ whenever $1 \le r$. -/
theorem gramPoly_linearIndep {p r : ℕ} (hr : 1 ≤ r) :
    LinearIndependent ℂ (fun x : Fin p × Fin p => gramPoly p r x.1 x.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ab
  let ev0 := MvPolynomial.aeval (R := ℂ) (S₁ := ℂ)
    (fun _ : Fin p × Fin r ⊕ Fin p × Fin r => (0 : ℂ))
  have hlap : ev0 (mixedLaplacian p r ab.1 ab.2 (∑ i, g i • gramPoly p r i.1 i.2)) = 0 := by
    rw [hg, map_zero, map_zero]
  simp only [map_sum, map_smul, smul_eq_mul] at hlap
  simp_rw [gramPoly_eq_mixedBilinear,
    (mixedBilinear_laplacian_and_ker_iff p r ab.1 ab.2 _ _ _).1] at hlap
  rw [Finset.sum_eq_single ab] at hlap
  · simp only [and_self, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ev0, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hlap
    have hr0 : ((r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hlap).resolve_right hr0
  · exact fun x _ hxne => by
      simp [show ¬ (ab.1 = x.1 ∧ ab.2 = x.2) from fun h => hxne (Prod.ext h.1.symm h.2.symm)]
  · exact fun h => False.elim (h (Finset.mem_univ ab))

/-- Bidegree-$(1, 1)$ dimension lower bounds for Gram, harmonic, and ambient spaces ($2 \le r$). -/
theorem finrank_bihomog_one_one_lb {p r : ℕ} (hr : 2 ≤ r)
    [FiniteDimensional ℂ (bihomogGram p r 1 1)]
    [FiniteDimensional ℂ (bihomogHarmonic p r 1 1)] :
    p ^ 2 ≤ Module.finrank ℂ (bihomogGram p r 1 1) ∧
      p ^ 2 ≤ Module.finrank ℂ (bihomogHarmonic p r 1 1) ∧
      2 * p ^ 2 ≤ Module.finrank ℂ (bihomogSpace p r 1 1) := by
  let gspan := Submodule.span ℂ (Set.range (fun x : Fin p × Fin p => gramPoly p r x.1 x.2))
  have hg_le : gspan ≤ bihomogGram p r 1 1 := Submodule.span_le.mpr (by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(gramMultiplier_maps_bihomog a b (bihomogSpace p r 0 0).zero_mem).1,
      Ideal.subset_span ⟨(a, b), rfl⟩⟩)
  have hfr_g : p ^ 2 ≤ Module.finrank ℂ (bihomogGram p r 1 1) := by
    have hcard : Module.finrank ℂ gspan = p ^ 2 := by
      rw [finrank_span_eq_card (gramPoly_linearIndep (by omega)),
        Fintype.card_prod, Fintype.card_fin, sq]
    exact hcard ▸ LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hg_le)
  let hfam : Fin p × Fin p → MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
    fun x => mixedBilinear p r x.1 x.2 (rootWeights r)
  have hli_h : LinearIndependent ℂ hfam := Fintype.linearIndependent_iff.mpr (fun g hg ab => by
    have hev := congrArg (rootEval hr ab) hg
    simp only [map_sum, map_smul, map_zero, hfam, rootEval_mixedBilinear,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hev
    exact hev)
  let hspan := Submodule.span ℂ (Set.range hfam)
  have hh_le : hspan ≤ bihomogHarmonic p r 1 1 := Submodule.span_le.mpr (by
    rintro _ ⟨x, rfl⟩
    exact (rootWeights_pluriharmonic hr x.1 x.2).2.2)
  have hfr_h : p ^ 2 ≤ Module.finrank ℂ (bihomogHarmonic p r 1 1) := by
    have hcard : Module.finrank ℂ hspan = p ^ 2 := by
      rw [finrank_span_eq_card hli_h, Fintype.card_prod, Fintype.card_fin, sq]
    exact hcard ▸ LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hh_le)
  have hsum := (orthog_decomp_gram_harmonic p r 1 1).2.2.1
  exact ⟨hfr_g, hfr_h, by omega⟩

/-- Radial invariant polynomial $\mathrm{Tr}(Z W^\mathsf{T}) = \sum_{a = 1}^p M_{a, a}(Z, W)$. -/
def tracePoly (p r : ℕ) : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ a : Fin p, gramPoly p r a a

/-- Radial Laplacian $\Delta_{\mathrm{tr}} = \sum_{a = 1}^p \Delta_{a, a}$. -/
def traceLaplacian (p r : ℕ) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ a : Fin p, mixedLaplacian p r a a

/-- Exact radial action $\Delta_{\mathrm{tr}}(\mathrm{Tr}(Z W^\mathsf{T})) = p r$. -/
theorem traceLaplacian_tracePoly (p r : ℕ) :
    traceLaplacian p r (tracePoly p r) = MvPolynomial.C ((p * r : ℕ) : ℂ) := by
  unfold traceLaplacian tracePoly
  rw [LinearMap.sum_apply]
  have hdiag : ∀ a : Fin p,
      mixedLaplacian p r a a (∑ c : Fin p, gramPoly p r c c) = MvPolynomial.C (r : ℂ) := fun a => by
    rw [map_sum]
    simp_rw [gramPoly_eq_mixedBilinear, (mixedBilinear_laplacian_and_ker_iff p r a a _ _ _).1]
    simp
  simp_rw [hdiag, ← map_sum]
  simp

/-! ### $\mathrm{U}(p)$-isotypic highest-weight pluriharmonic components and center law -/

/-- Complexified $\mathfrak{u}(p)$ oscillator generator $L_{a, b} = E^Z_{a, b} - E^W_{b, a}$. -/
def unitaryLieOp (p r : ℕ) (a b : Fin p) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  holoEuler p r a b - antiEuler p r b a

/-- Central $\mathfrak{u}(1) \subset \mathfrak{u}(p)$ operator $\sum_{a = 1}^p L_{a, a}$. -/
def centerOp (p r : ℕ) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  ∑ a : Fin p, unitaryLieOp p r a a

/-- Kashiwara–Vergne $\det^k$-twisted central $\mathfrak{u}(p)$ operator $Z + p k I$. -/
def detShiftOp (p r : ℕ) (k : ℤ) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ →ₗ[ℂ]
      MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ where
  toFun P := centerOp p r P + (((p : ℤ) * k : ℤ) : ℂ) • P
  map_add' P Q := by
    simp only [map_add, smul_add]
    abel
  map_smul' c P := by simp only [map_smul, RingHom.id_apply, smul_add, smul_comm c]

/-- Cartan–Weyl highest-weight $\mathrm{U}(p)$-isotypic pluriharmonic subspace of weight $\mu$. -/
def isotypicSpace (p r d₁ d₂ : ℕ) (μ : Fin p → ℤ) :
    Submodule ℂ (MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) where
  carrier := {P | P ∈ bihomogHarmonic p r d₁ d₂ ∧
    (∀ a : Fin p, unitaryLieOp p r a a P = (μ a : ℂ) • P) ∧
    (∀ a b : Fin p, a < b → unitaryLieOp p r a b P = 0)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ => ⟨(bihomogHarmonic p r d₁ d₂).add_mem hP.1 hQ.1,
    fun a => by rw [map_add, hP.2.1 a, hQ.2.1 a, smul_add],
    fun a b hab => by rw [map_add, hP.2.2 a b hab, hQ.2.2 a b hab, add_zero]⟩
  smul_mem' := fun c {P} hP => ⟨(bihomogHarmonic p r d₁ d₂).smul_mem c hP.1,
    fun a => by rw [map_smul, hP.2.1 a, smul_comm],
    fun a b hab => by rw [map_smul, hP.2.2 a b hab, smul_zero]⟩

/-- Every $\mathrm{U}(p)$-isotypic highest-weight pluriharmonic subspace is finite-dimensional. -/
scoped instance instFiniteIsotypic (p r d₁ d₂ : ℕ) (μ : Fin p → ℤ) :
    FiniteDimensional ℂ (isotypicSpace p r d₁ d₂ μ) := by
  have hle : isotypicSpace p r d₁ d₂ μ ≤ bihomogHarmonic p r d₁ d₂ := fun _ hP => hP.1
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Fock–Fischer adjointness $L_{a, b}^* = L_{b, a}$ and $\mathfrak{u}(p)$-annihilation of trace. -/
theorem unitaryLieOp_adj_and_trace (p r : ℕ) (a b : Fin p)
    (P Q : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ) :
    fockInner (unitaryLieOp p r a b P) Q = fockInner P (unitaryLieOp p r b a Q) ∧
      unitaryLieOp p r a b (tracePoly p r) = 0 := by
  have hX_adj : ∀ (w : Fin p × Fin r ⊕ Fin p × Fin r) (X Y : MvPolynomial _ ℂ),
      fockInner (MvPolynomial.X w * X) Y = fockInner X ((MvPolynomial.pderiv w) Y) :=
    fun w X Y => by
      rw [← star_star (fockInner (MvPolynomial.X w * X) Y),
        (fockInner_add_and_symm _ 0 0 Y 0 0).2.2,
        ← fockInner_pderiv_adj, (fockInner_add_and_symm _ 0 0 X 0 0).2.2]
  refine ⟨?_, ?_⟩
  · have heH : fockInner (holoEuler p r a b P) Q = fockInner P (holoEuler p r b a Q) := by
      rw [holoEuler_apply, holoEuler_apply, fockInner_sum_left, fockInner_sum_right]
      exact Finset.sum_congr rfl (fun j _ =>
        (hX_adj (Sum.inl (a, j)) _ Q).trans (fockInner_pderiv_adj (Sum.inl (b, j)) P _))
    have heA : fockInner (antiEuler p r b a P) Q = fockInner P (antiEuler p r a b Q) := by
      rw [antiEuler_apply, antiEuler_apply, fockInner_sum_left, fockInner_sum_right]
      exact Finset.sum_congr rfl (fun j _ =>
        (hX_adj (Sum.inr (b, j)) _ Q).trans (fockInner_pderiv_adj (Sum.inr (a, j)) P _))
    have hl : unitaryLieOp p r a b P = holoEuler p r a b P + (-1 : ℂ) • antiEuler p r b a P := by
      rw [unitaryLieOp, LinearMap.sub_apply, sub_eq_add_neg, neg_one_smul]
    have hr_eq : unitaryLieOp p r b a Q = holoEuler p r b a Q + (-1 : ℂ) • antiEuler p r a b Q := by
      rw [unitaryLieOp, LinearMap.sub_apply, sub_eq_add_neg, neg_one_smul]
    rw [hl, hr_eq, (fockInner_add_and_symm 0 _ _ Q 0 0).1,
      (fockInner_smul_laws (-1 : ℂ) _ Q).1, (fockInner_add_and_symm P 0 0 0 _ _).2.1,
      (fockInner_smul_laws (-1 : ℂ) P _).2, heH, heA]
    simp
  · unfold unitaryLieOp tracePoly
    rw [LinearMap.sub_apply, holoEuler_apply, antiEuler_apply]
    have hH : ∀ j : Fin r, (MvPolynomial.pderiv (Sum.inl (b, j))) (∑ c : Fin p, gramPoly p r c c) =
        antiVar p r b j := fun j => by
      unfold gramPoly holoVar antiVar
      rw [map_sum, Finset.sum_eq_single b
        (fun c _ hc => by
          rw [map_sum]
          exact Finset.sum_eq_zero (fun k _ => by
            rw [pderiv_X_mul_X]
            simp [hc]))
        (fun h => False.elim (h (Finset.mem_univ b))), map_sum, Finset.sum_eq_single j
        (fun k _ hk => by
          rw [pderiv_X_mul_X]
          simp [hk])
        (fun h => False.elim (h (Finset.mem_univ j))), pderiv_X_mul_X]
      simp
    have hA : ∀ j : Fin r, (MvPolynomial.pderiv (Sum.inr (a, j))) (∑ c : Fin p, gramPoly p r c c) =
        holoVar p r a j := fun j => by
      unfold gramPoly holoVar antiVar
      rw [map_sum, Finset.sum_eq_single a
        (fun c _ hc => by
          rw [map_sum]
          exact Finset.sum_eq_zero (fun k _ => by
            rw [pderiv_X_mul_X]
            simp [hc]))
        (fun h => False.elim (h (Finset.mem_univ a))), map_sum, Finset.sum_eq_single j
        (fun k _ hk => by
          rw [pderiv_X_mul_X]
          simp [hk])
        (fun h => False.elim (h (Finset.mem_univ j))), pderiv_X_mul_X]
      simp
    simp_rw [hH, hA, mul_comm (antiVar p r b _)]
    exact sub_self _

/-- Central $\mathfrak{u}(p)$ character $\deg_Z - \deg_W$ and $\det^k$-shifted weight law. -/
theorem centerOp_and_detShift_bihomog {p r d₁ d₂ : ℕ} (k : ℤ)
    {P : MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ} (hP : P ∈ bihomogSpace p r d₁ d₂) :
    centerOp p r P = (((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℂ) • P ∧
      detShiftOp p r k P = (((d₁ : ℤ) - (d₂ : ℤ) + (p : ℤ) * k : ℤ) : ℂ) • P := by
  have hcent : centerOp p r P = (((d₁ : ℤ) - (d₂ : ℤ) : ℤ) : ℂ) • P := by
    conv_lhs => rw [P.as_sum, map_sum]
    conv_rhs => rw [P.as_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hd := hP m hm
    unfold centerOp unitaryLieOp
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.sub_apply, (euler_monomial _ m (P.coeff m)).1,
      (euler_monomial _ m (P.coeff m)).2, ← sub_smul, ← Finset.sum_smul, Finset.sum_sub_distrib,
      ← Nat.cast_sum, (bidegree_add_and_row_sum m 0).2.2.1, (bidegree_add_and_row_sum m 0).2.2.2,
      hd.1, hd.2]
    push_cast
    rfl
  refine ⟨hcent, ?_⟩
  change centerOp p r P + (((p : ℤ) * k : ℤ) : ℂ) • P = _
  rw [hcent, ← add_smul]
  push_cast
  rfl

/-- Dimension bounds, center law, and orthogonality across distinct $\mathrm{U}(p)$-weights. -/
theorem isotypicSpace_finitedim_and_orthog (p r d₁ d₂ : ℕ) (μ ν : Fin p → ℤ)
    [FiniteDimensional ℂ (isotypicSpace p r d₁ d₂ μ)]
    [FiniteDimensional ℂ (bihomogHarmonic p r d₁ d₂)] :
    Module.finrank ℂ (isotypicSpace p r d₁ d₂ μ) ≤ Module.finrank ℂ (bihomogHarmonic p r d₁ d₂) ∧
      (∀ P ∈ isotypicSpace p r d₁ d₂ μ, P ≠ 0 →
        0 < Module.finrank ℂ (isotypicSpace p r d₁ d₂ μ)) ∧
      (∀ P ∈ isotypicSpace p r d₁ d₂ μ, P ≠ 0 → ∑ a : Fin p, μ a = (d₁ : ℤ) - (d₂ : ℤ)) ∧
      (μ ≠ ν → ∀ P ∈ isotypicSpace p r d₁ d₂ μ,
        ∀ Q ∈ isotypicSpace p r d₁ d₂ ν, fockInner P Q = 0) := by
  have hle_iso : isotypicSpace p r d₁ d₂ μ ≤ bihomogHarmonic p r d₁ d₂ := fun _ hP => hP.1
  have hcent_mu :
      ∀ P ∈ isotypicSpace p r d₁ d₂ μ, centerOp p r P = (((∑ a : Fin p, μ a : ℤ) : ℂ)) • P := by
    intro P hP
    unfold centerOp
    rw [LinearMap.sum_apply]
    simp_rw [hP.2.1, ← Finset.sum_smul, Int.cast_sum]
  refine ⟨LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle_iso),
    fun P hP hP0 =>
      Module.finrank_pos_iff.mpr ⟨⟨⟨P, hP⟩, 0, fun h => hP0 (congrArg Subtype.val h)⟩⟩,
    fun P hP hP0 => ?_, fun hne P hP Q hQ => ?_⟩
  · have hdiff : (((∑ a : Fin p, μ a : ℤ) - ((d₁ : ℤ) - (d₂ : ℤ)) : ℤ) : ℂ) • P = 0 := by
      rw [Int.cast_sub, sub_smul, ← hcent_mu P hP,
        ← (centerOp_and_detShift_bihomog 0 hP.1.1).1, sub_self]
    exact (smul_eq_zero.mp hdiff).elim (fun hsc => sub_eq_zero.mp (Int.cast_eq_zero.mp hsc))
      (fun hpz => False.elim (hP0 hpz))
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    have h1 : (μ a : ℂ) * fockInner P Q = fockInner (unitaryLieOp p r a a P) Q := by
      rw [hP.2.1 a, (fockInner_smul_laws (μ a : ℂ) P Q).1]
      simp
    have h2 : (ν a : ℂ) * fockInner P Q = fockInner P (unitaryLieOp p r a a Q) := by
      rw [hQ.2.1 a, (fockInner_smul_laws (ν a : ℂ) P Q).2]
    have hmul0 : ((μ a : ℂ) - (ν a : ℂ)) * fockInner P Q = 0 := by
      rw [sub_mul, h1, h2, (unitaryLieOp_adj_and_trace p r a a P Q).1, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (fun h => ha (Int.cast_injective h)))

/-- Non-vacuity of `isotypicSpace` via the coordinate $z_{0, 0}$ ($1 \le p, 2 \le r$). -/
theorem holoVar_mem_isotypicSpace {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    holoVar p r ⟨0, hp⟩ ⟨0, by omega⟩ ≠ 0 ∧
      holoVar p r ⟨0, hp⟩ ⟨0, by omega⟩ ∈
        isotypicSpace p r 1 0 (fun a => if a.val = 0 then 1 else 0) := by
  let a₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin r := ⟨0, by omega⟩
  have hne : holoVar p r a₀ j₀ ≠ 0 := fun h0 => by
    simpa [holoVar] using congrArg (fun P => P.coeff (Finsupp.single (Sum.inl (a₀, j₀)) 1)) h0
  refine ⟨hne, ⟨(coord_mem_bihomog p r a₀ a₀ j₀).1,
    mem_jointHarmonic_iff.mpr (fun u v => lap_h0 u v (coord_mem_bihomog p r a₀ a₀ j₀).1)⟩,
    fun a => ?_, fun a b hab => ?_⟩
  · change unitaryLieOp p r a a (MvPolynomial.monomial (Finsupp.single (Sum.inl (a₀, j₀)) 1) 1) =
      ((if a.val = 0 then (1 : ℤ) else 0 : ℤ) : ℂ) •
        MvPolynomial.monomial (Finsupp.single (Sum.inl (a₀, j₀)) 1) 1
    rw [unitaryLieOp, LinearMap.sub_apply, (euler_monomial a _ 1).1, (euler_monomial a _ 1).2]
    have hrA : rowAntiDeg a (Finsupp.single (Sum.inl (a₀, j₀)) 1) = 0 :=
      Finset.sum_eq_zero (fun _ _ => by simp)
    rw [hrA, Nat.cast_zero, zero_smul, sub_zero]
    unfold rowHoloDeg
    by_cases ha : a = a₀
    · subst ha
      rw [Finset.sum_eq_single j₀ (fun k _ hk => by simp [hk.symm])
        (fun h => False.elim (h (Finset.mem_univ j₀)))]
      simp [a₀]
    · rw [Finset.sum_eq_zero (fun k _ => by simp [ha])]
      simp [show a.val ≠ 0 from fun h => ha (Fin.ext h)]
  · change unitaryLieOp p r a b (holoVar p r a₀ j₀) = 0
    rw [unitaryLieOp, LinearMap.sub_apply, holoEuler_apply, antiEuler_apply]
    have hb : a₀ ≠ b := by
      rintro rfl
      exact Nat.not_lt_zero a.val hab
    rw [Finset.sum_eq_zero (fun k _ => by
        unfold holoVar
        rw [MvPolynomial.pderiv_X_of_ne (by simp [hb]), mul_zero]),
      Finset.sum_eq_zero (fun k _ => by simp [holoVar]), sub_zero]

/-! ### Closed ground realizations and sharpness across small unitary dual pairs -/

/-- Bi-degree grading parameters $(p, r, d_1, d_2)$ for $(\mathrm{U}(p), \mathrm{U}(r, r))$. -/
@[scoped ext]
structure DualPairGrading where
  /-- Compact unitary rank $p$ of $\mathrm{U}(p)$. -/
  compactRank : ℕ
  /-- Quasi-split Hermitian rank $r$ of $\mathrm{U}(r, r)$. -/
  hermitianRank : ℕ
  /-- Holomorphic homogeneous degree $d_1$. -/
  holoDegree : ℕ
  /-- Antiholomorphic homogeneous degree $d_2$. -/
  antiDegree : ℕ

/-- Canonical `Inhabited` instance for `DualPairGrading`. -/
scoped instance instInhabitedGrading : Inhabited DualPairGrading := ⟨⟨1, 2, 1, 1⟩⟩

/-- Projection simp law for `DualPairGrading.compactRank`. -/
@[scoped simp]
theorem DualPairGrading_compactRank_mk (p r d₁ d₂ : ℕ) :
    (DualPairGrading.mk p r d₁ d₂).compactRank = p := rfl

/-- Admissibility predicate $1 \le p$, $2 \le r$, and positive bidegrees for `DualPairGrading`. -/
def IsAdmissibleGrading (G : DualPairGrading) : Prop :=
  1 ≤ G.compactRank ∧ 2 ≤ G.hermitianRank ∧ 1 ≤ G.holoDegree ∧ 1 ≤ G.antiDegree

/-- Ground grading realization for $(\mathrm{U}(1), \mathrm{U}(2, 2))$ at bidegree $(3, 4)$. -/
def gradingU12 : DualPairGrading := ⟨1, 2, 3, 4⟩

/-- Ground grading realization for $(\mathrm{U}(2), \mathrm{U}(3, 3))$ at bidegree $(4, 1)$. -/
def gradingU23 : DualPairGrading := ⟨2, 3, 4, 1⟩

/-- Ground grading realization for $(\mathrm{U}(3), \mathrm{U}(5, 5))$ at bidegree $(2, 6)$. -/
def gradingU35 : DualPairGrading := ⟨3, 5, 2, 6⟩

/-- Closed verification that `gradingU12`, `gradingU23`, and `gradingU35` are admissible. -/
theorem ground_gradings_admissible :
    IsAdmissibleGrading gradingU12 ∧ IsAdmissibleGrading gradingU23 ∧
      IsAdmissibleGrading gradingU35 := by
  unfold IsAdmissibleGrading gradingU12 gradingU23 gradingU35
  dsimp
  omega

/-- Closed field-projection relations across `gradingU12`, `gradingU23`, and `gradingU35`. -/
theorem ground_gradings_bidegrees :
    gradingU12.compactRank + gradingU23.hermitianRank = gradingU23.holoDegree ∧
      gradingU35.holoDegree + gradingU12.antiDegree = gradingU35.antiDegree :=
  ⟨rfl, rfl⟩

/-- Row-indexed column-weighted mixed bilinear form $(a, b, c)$. -/
@[scoped ext]
structure MixedBilinearForm (p r : ℕ) where
  /-- Holomorphic row index $a \in \{0, \dots, p - 1\}$. -/
  holoRow : Fin p
  /-- Antiholomorphic row index $b \in \{0, \dots, p - 1\}$. -/
  antiRow : Fin p
  /-- Column weight vector $c : \mathrm{Fin}\, r \to \mathbb{C}$. -/
  colWeights : Fin r → ℂ

/-- Canonical `Inhabited` instance for `MixedBilinearForm p r` when `p` is nonzero. -/
scoped instance instInhabitedForm (p r : ℕ) [NeZero p] : Inhabited (MixedBilinearForm p r) :=
  ⟨⟨0, 0, fun j => (j.val : ℂ)⟩⟩

/-- Polynomial evaluation $\sum_{j = 1}^r c_j z_{a, j} w_{b, j}$ of a `MixedBilinearForm`. -/
def evalMixedForm {p r : ℕ} (B : MixedBilinearForm p r) :
    MvPolynomial (Fin p × Fin r ⊕ Fin p × Fin r) ℂ :=
  mixedBilinear p r B.holoRow B.antiRow B.colWeights

/-- Simp evaluation law for `evalMixedForm` on a constructed `MixedBilinearForm`. -/
@[scoped simp]
theorem evalMixedForm_mk {p r : ℕ} (a b : Fin p) (c : Fin r → ℂ) :
    evalMixedForm (MixedBilinearForm.mk a b c) = mixedBilinear p r a b c := rfl

/-- Off-diagonal non-degenerate traceless predicate for `MixedBilinearForm`. -/
def IsTracelessForm {p r : ℕ} (B : MixedBilinearForm p r) : Prop :=
  B.holoRow ≠ B.antiRow ∧ (∑ j : Fin r, B.colWeights j = 0) ∧ ∃ j : Fin r, B.colWeights j ≠ 0

/-- Traceless mixed bilinear ground form for $(\mathrm{U}(2), \mathrm{U}(2, 2))$. -/
def formU22 : MixedBilinearForm 2 2 := ⟨0, 1, ![1, -1]⟩

/-- Traceless mixed bilinear ground form for $(\mathrm{U}(2), \mathrm{U}(3, 3))$. -/
def formU23 : MixedBilinearForm 2 3 := ⟨1, 0, ![2, 3, -5]⟩

/-- Traceless mixed bilinear ground form for $(\mathrm{U}(3), \mathrm{U}(2, 2))$. -/
def formU32 : MixedBilinearForm 3 2 := ⟨2, 0, ![3, -3]⟩

/-- Non-traceless mixed bilinear sharpness form for $(\mathrm{U}(2), \mathrm{U}(3, 3))$. -/
def traceFormU23 : MixedBilinearForm 2 3 := ⟨0, 1, ![4, 5, 6]⟩

/-- Closed verification that `formU22`, `formU23`, and `formU32` satisfy `IsTracelessForm`. -/
theorem ground_forms_traceless :
    IsTracelessForm formU22 ∧ IsTracelessForm formU23 ∧
      IsTracelessForm formU32 ∧ formU32.holoRow ≠ formU32.antiRow := by
  have h1 : IsTracelessForm formU22 :=
    ⟨fun h => absurd (congrArg Fin.val h) (by norm_num [formU22]),
      by norm_num [formU22, Fin.sum_univ_two], ⟨0, by norm_num [formU22]⟩⟩
  have h2 : IsTracelessForm formU23 :=
    ⟨fun h => absurd (congrArg Fin.val h) (by norm_num [formU23]),
      by norm_num [formU23, Fin.sum_univ_three], ⟨0, by norm_num [formU23]⟩⟩
  have h3 : IsTracelessForm formU32 :=
    ⟨fun h => absurd (congrArg Fin.val h) (by norm_num [formU32]),
      by norm_num [formU32, Fin.sum_univ_two], ⟨0, by norm_num [formU32]⟩⟩
  exact ⟨h1, h2, h3, h3.1⟩

/-- Verification that `formU22`, `formU23`, and `formU32` evaluate into $\mathcal{H}_{1, 1}$. -/
theorem ground_forms_pluriharmonic :
    evalMixedForm formU22 ∈ bihomogHarmonic 2 2 1 1 ∧
      evalMixedForm formU23 ∈ bihomogHarmonic 2 3 1 1 ∧
      evalMixedForm formU32 ∈ bihomogHarmonic 3 2 1 1 ∧
      formU23.colWeights 0 + formU23.colWeights 1 + formU23.colWeights 2 = 0 := by
  have hbi : ∀ {p r : ℕ} (B : MixedBilinearForm p r),
      (∑ j : Fin r, B.colWeights j = 0) → evalMixedForm B ∈ bihomogHarmonic p r 1 1 := by
    intro p r B hsum
    refine ⟨?_, (mixedBilinear_laplacian_and_ker_iff p r B.holoRow B.antiRow
      B.holoRow B.antiRow B.colWeights).2.mpr hsum⟩
    unfold evalMixedForm mixedBilinear
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
    simpa using bihomogSpace_mul_mem (coord_mem_bihomog p r B.holoRow B.antiRow j).1
      (coord_mem_bihomog p r B.holoRow B.antiRow j).2
  exact ⟨hbi formU22 ground_forms_traceless.1.2.1, hbi formU23 ground_forms_traceless.2.1.2.1,
    hbi formU32 ground_forms_traceless.2.2.1.2.1, by norm_num [formU23]⟩

/-- Closed sharpness verification that `traceFormU23` and `tracePoly 2 2` fail pluriharmonicity. -/
theorem ground_traceForm_sharpness :
    ¬ IsTracelessForm traceFormU23 ∧
      mixedLaplacian 2 3 traceFormU23.holoRow traceFormU23.antiRow
        (evalMixedForm traceFormU23) = MvPolynomial.C 15 ∧
      evalMixedForm traceFormU23 ∉ jointHarmonic 2 3 ∧
      tracePoly 2 2 ∉ jointHarmonic 2 2 := by
  have hsum15 : ∑ j : Fin 3, traceFormU23.colWeights j = 15 := by
    norm_num [traceFormU23, Fin.sum_univ_three]
  refine ⟨fun htr => ?_, ?_, ?_, ?_⟩
  · have h0 := htr.2.1
    rw [hsum15] at h0
    norm_num at h0
  · unfold evalMixedForm
    rw [(mixedBilinear_laplacian_and_ker_iff 2 3 traceFormU23.holoRow traceFormU23.antiRow
      traceFormU23.holoRow traceFormU23.antiRow traceFormU23.colWeights).1]
    simp [hsum15]
  · unfold evalMixedForm
    rw [(mixedBilinear_laplacian_and_ker_iff 2 3 traceFormU23.holoRow traceFormU23.antiRow
      traceFormU23.holoRow traceFormU23.antiRow traceFormU23.colWeights).2, hsum15]
    norm_num
  · intro hmem
    have htr_lap : traceLaplacian 2 2 (tracePoly 2 2) = 0 := by
      unfold traceLaplacian
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero (fun a _ => (mem_jointHarmonic_iff.mp hmem) a a)
    rw [traceLaplacian_tracePoly 2 2] at htr_lap
    have hc := congrArg (MvPolynomial.eval 0) htr_lap
    norm_num at hc

/-- Pluriharmonic dimension lower bounds on the rank-$2$ Hermitian pairs $(1, 2)$ and $(2, 2)$. -/
theorem ground_harmonic_finrank_r2 :
    FiniteDimensional ℂ (bihomogHarmonic 1 2 1 1) ∧
      FiniteDimensional ℂ (bihomogHarmonic 2 2 1 1) ∧
      1 ≤ Module.finrank ℂ (bihomogHarmonic 1 2 1 1) ∧
      4 ≤ Module.finrank ℂ (bihomogHarmonic 2 2 1 1) := by
  have h12 := (finrank_bihomog_one_one_lb (p := 1) (r := 2) (by omega)).2.1
  have h22 := (finrank_bihomog_one_one_lb (p := 2) (r := 2) (by omega)).2.1
  exact ⟨instFiniteHarmonic 1 2 1 1, instFiniteHarmonic 2 2 1 1, by omega, by omega⟩

/-- Pluriharmonic dimension lower bounds on the higher-rank pairs $(2, 3)$ and $(3, 2)$. -/
theorem ground_harmonic_finrank_higher :
    FiniteDimensional ℂ (bihomogHarmonic 2 3 1 1) ∧
      FiniteDimensional ℂ (bihomogHarmonic 3 2 1 1) ∧
      4 ≤ Module.finrank ℂ (bihomogHarmonic 2 3 1 1) ∧
      9 ≤ Module.finrank ℂ (bihomogHarmonic 3 2 1 1) := by
  have h23 := (finrank_bihomog_one_one_lb (p := 2) (r := 3) (by omega)).2.1
  have h32 := (finrank_bihomog_one_one_lb (p := 3) (r := 2) (by omega)).2.1
  exact ⟨instFiniteHarmonic 2 3 1 1, instFiniteHarmonic 3 2 1 1, by omega, by omega⟩

end RepresentationTheory.RealReductive.UnitaryJointHarmonic
