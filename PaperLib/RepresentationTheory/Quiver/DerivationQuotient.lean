module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.WallCrossing
public import Mathlib.Data.Matrix.Mul
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Rescale
public import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous

/-!
# Twisted Superpotentials, Truncated Arrow Derivations, and Derivation-Quotient Algebras

For a commutative ring `k` and quiver `Q`, this module develops the Bocklandt–Schedler–Wemyss
theory of twisted superpotentials, truncated left and right arrow derivations, derivation-quotient
algebras, canonical vertex relation matrices, and standardness on `TauCeti.PathAlgebra`:

1. Graded path-algebra automorphisms (`IsGradedPathAlgAut`, closed under inversion),
   vertex-permuting graded automorphisms (`IsVertexPermutingAut`), unit arrow rescalings
   (`rescaleAlgEquiv`), twisted cyclic shifts (`cyclicShift`), and twisted superpotentials
   (`IsTwistedSuperpotential`).
2. Truncated left/right arrow derivations (`leftTruncDeriv`, `rightTruncDeriv`), their
   commutativity and arrow decompositions, homogeneous derivation-quotient ideals
   (`derivationQuotientIdeal`), derivation-quotient algebras (`DerivationQuotient`), and left/right
   ideal coincidence for twisted superpotentials.
3. Canonical vertex relation matrices `superpotentialMatrixM` (`M_v^{\mathrm{can}}`) and
   `superpotentialMatrixN` (`N_v^{\mathrm{can}}`), bilinear factorizations of `ω * e_v` and
   `e_v * ω`, the intertwiner `M_v^{\mathrm{can}} = N_{σ v}^{\mathrm{can}} * Q_v`, and
   `IsStandardMatrixPair`.
4. Concrete witnesses on `ThreeLoopQuiver`: the 3D quantum polynomial ring `T_{p, q, r}` (twisted
   superpotential, explicit `M^{\mathrm{can}}`, `N^{\mathrm{can}}`, diagonal intertwiner
   `diag(pq, r/p, (qr)⁻¹)`) and a non-superpotential cubic negative witness.

## Main declarations

* `TauCeti.PathAlgebra.TotalArrow`, `TauCeti.PathAlgebra.InArrow`, `TauCeti.PathAlgebra.OutArrow`
* `TauCeti.PathAlgebra.IsGradedPathAlgAut`, `TauCeti.PathAlgebra.IsVertexPermutingAut`,
  `TauCeti.PathAlgebra.rescaleAlgEquiv`, `TauCeti.PathAlgebra.cyclicShift`,
  `TauCeti.PathAlgebra.IsTwistedSuperpotential`
* `TauCeti.PathAlgebra.leftTruncDeriv`, `TauCeti.PathAlgebra.rightTruncDeriv`,
  `TauCeti.PathAlgebra.sum_ofArrow_mul_leftTruncDeriv`,
  `TauCeti.PathAlgebra.sum_rightTruncDeriv_mul_ofArrow`,
  `TauCeti.PathAlgebra.leftTruncDeriv_rightTruncDeriv_comm`
* `TauCeti.PathAlgebra.derivationQuotientIdeal`, `TauCeti.PathAlgebra.rightDerivationQuotientIdeal`,
  `TauCeti.PathAlgebra.DerivationQuotient`,
  `TauCeti.PathAlgebra.isHomogeneous_derivationQuotientIdeal`,
  `TauCeti.PathAlgebra.derivationQuotientIdeal_eq_rightDerivationQuotientIdeal`
* `TauCeti.PathAlgebra.superpotentialMatrixM`, `TauCeti.PathAlgebra.superpotentialMatrixN`,
  `TauCeti.PathAlgebra.outArrowMatrix`, `TauCeti.PathAlgebra.outArrowInvMatrix`,
  `TauCeti.PathAlgebra.superpotentialMatrixM_eq_superpotentialMatrixN_mul`,
  `TauCeti.PathAlgebra.IsStandardMatrixPair`,
  `TauCeti.PathAlgebra.isStandardMatrixPair_superpotentialMatrixM_superpotentialMatrixN`
* `TauCeti.PathAlgebra.quantumThreeSpaceSuperpotential`, `TauCeti.PathAlgebra.quantumThreeSpaceAut`,
  `TauCeti.PathAlgebra.isTwistedSuperpotential_quantumThreeSpace`,
  `TauCeti.PathAlgebra.quantumThreeSpace_superpotentialMatrixM_eq_mul_diagonal`,
  `TauCeti.PathAlgebra.not_isTwistedSuperpotential_cubicMonomial`
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver _root_.DirectSum

universe u v w

/-! ### Arrow index types and induction helpers -/
section ArrowIndices
/-- The total type of all arrows of a quiver `Q`, pairing source, target, and arrow. -/
abbrev TotalArrow (Q : Type u) [Quiver.{v} Q] : Type _ := Σ a b : Q, a ⟶ b

/-- The type of arrows of `Q` with target vertex `v`. -/
abbrev InArrow (Q : Type u) [Quiver.{v} Q] (v : Q) : Type _ := Σ a : Q, a ⟶ v

/-- The type of arrows of `Q` with source vertex `v`. -/
abbrev OutArrow (Q : Type u) [Quiver.{v} Q] (v : Q) : Type _ := Σ b : Q, v ⟶ b

private lemma totalArrow_inj {Q : Type u} [Quiver.{v} Q] {s₁ t₁ s₂ t₂ : Q}
    {a₁ : s₁ ⟶ t₁} {a₂ : s₂ ⟶ t₂}
    (h : (⟨s₁, t₁, a₁⟩ : TotalArrow Q) = ⟨s₂, t₂, a₂⟩) : s₁ = s₂ ∧ t₁ = t₂ ∧ HEq a₁ a₂ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h); exact ⟨rfl, rfl, h⟩

private lemma totalPath_toPath_eq_iff {Q : Type u} [Quiver.{v} Q] {s₁ t₁ s₂ t₂ : Q}
    (a₁ : s₁ ⟶ t₁) (a₂ : s₂ ⟶ t₂) :
    (⟨s₁, t₁, a₁.toPath⟩ : Quiver.TotalPath Q) = ⟨s₂, t₂, a₂.toPath⟩ ↔
      (⟨s₁, t₁, a₁⟩ : TotalArrow Q) = ⟨s₂, t₂, a₂⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h; obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    obtain rfl := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq h)); rfl
  · obtain ⟨rfl, rfl, h⟩ := totalArrow_inj h; obtain rfl := eq_of_heq h; rfl

private lemma outArrow_toPath_eq_iff {Q : Type u} [Quiver.{v} Q] {s : Q} (a₁ a₂ : OutArrow Q s) :
    (⟨s, a₁.1, a₁.2.toPath⟩ : Quiver.TotalPath Q) = ⟨s, a₂.1, a₂.2.toPath⟩ ↔ a₁ = a₂ := by
  rcases a₁ with ⟨t₁, e₁⟩; rcases a₂ with ⟨t₂, e₂⟩; rw [totalPath_toPath_eq_iff]
  exact ⟨fun h ↦ by obtain ⟨-, rfl, h⟩ := totalArrow_inj h; obtain rfl := eq_of_heq h; rfl,
    fun h ↦ by cases h; rfl⟩

@[elab_as_elim] private lemma path_cases_first {Q : Type u} [Quiver.{v} Q]
    {P : ∀ {s t : Q}, _root_.Quiver.Path s t → Prop}
    (hnil : ∀ s, P (_root_.Quiver.Path.nil (a := s)))
    (hcons : ∀ {s m t : Q} (a : s ⟶ m) (q : _root_.Quiver.Path m t), P (a.toPath.comp q))
    {s t : Q} (p : _root_.Quiver.Path s t) : P p := by
  have h := (pathFirstArrowEquiv s t).symm_apply_apply p
  cases hs : pathFirstArrowEquiv s t p with
  | inl h' => obtain ⟨rfl⟩ := h'; rw [hs, pathFirstArrowEquiv_symm_inl] at h; exact h ▸ hnil s
  | inr w => obtain ⟨m, a, q⟩ := w; rw [hs, pathFirstArrowEquiv_symm_inr] at h; exact h ▸ hcons a q

@[elab_as_elim] private lemma ofPath_lin_eq {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q]
    {P : pathAlgebra k Q → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : k) x, P x → P (c • x))
    (hpath : ∀ {s t : Q} (p : _root_.Quiver.Path s t), P (ofPath ⟨s, t, p⟩))
    (x : pathAlgebra k Q) : P x := by
  induction x using induction_linear with
  | zero => exact h0
  | add _ _ ih1 ih2 => exact hadd _ _ ih1 ih2
  | single p c => rw [single_eq_smul_ofPath]; exact hsmul c _ (hpath p.2.2)

@[elab_as_elim] private lemma grade_lin_eq {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q]
    {n : ℕ} {P : pathAlgebra k Q → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : k) x, P x → P (c • x))
    (hpath : ∀ {s t : Q} (p : _root_.Quiver.Path s t), p.length = n → P (ofPath ⟨s, t, p⟩))
    {x : pathAlgebra k Q} (hx : x ∈ grade k Q n) : P x := by
  have hx' := (grade_eq_span_range k Q n).le hx; clear hx
  induction hx' using Submodule.span_induction with
  | mem _ hu => obtain ⟨⟨⟨s, t, p⟩, hp⟩, rfl⟩ := hu; exact hpath p hp
  | zero => exact h0
  | add _ _ _ _ ih1 ih2 => exact hadd _ _ ih1 ih2
  | smul c _ _ ih => exact hsmul c _ ih
end ArrowIndices

/-! ### Graded and vertex-permuting path-algebra automorphisms -/
section GradedAut
variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A `k`-algebra automorphism `μ` of `pathAlgebra k Q` is **graded** if it maps each path-length
homogeneous component `grade k Q n` into itself. -/
def IsGradedPathAlgAut (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) : Prop :=
  ∀ n : ℕ, ∀ x ∈ grade k Q n, μ x ∈ grade k Q n

theorem isGradedPathAlgAut_def (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) :
    IsGradedPathAlgAut μ ↔ ∀ n : ℕ, ∀ x ∈ grade k Q n, μ x ∈ grade k Q n := Iff.rfl

theorem IsGradedPathAlgAut.refl :
    IsGradedPathAlgAut (AlgEquiv.refl : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) := fun _ _ hx ↦ hx

theorem IsGradedPathAlgAut.trans {μ ν : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ : IsGradedPathAlgAut μ) (hν : IsGradedPathAlgAut ν) : IsGradedPathAlgAut (μ.trans ν) :=
  fun n x hx ↦ hν n (μ x) (hμ n x hx)

/-- The inverse of a graded path-algebra automorphism is again graded. -/
theorem IsGradedPathAlgAut.symm {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ : IsGradedPathAlgAut μ) : IsGradedPathAlgAut μ.symm := by
  classical
  intro n y hy
  let d := DirectSum.decompose (grade k Q) (μ.symm y)
  have hsum : μ.symm y = ∑ m ∈ d.support, (d m : pathAlgebra k Q) :=
    (DirectSum.sum_support_decompose (grade k Q) (μ.symm y)).symm
  have hdec : DirectSum.decompose (grade k Q) y = ∑ m ∈ d.support,
      DirectSum.of (fun i ↦ grade k Q i) m ⟨μ (d m : pathAlgebra k Q), hμ m _ (d m).2⟩ := by
    have hμy : y = ∑ m ∈ d.support, μ (d m : pathAlgebra k Q) := by
      have h1 := congrArg μ hsum; rwa [AlgEquiv.apply_symm_apply, map_sum] at h1
    conv_lhs => rw [hμy]
    rw [show DirectSum.decompose (grade k Q) (∑ m ∈ d.support, μ (d m : pathAlgebra k Q)) =
        ∑ m ∈ d.support, DirectSum.decompose (grade k Q) (μ (d m : pathAlgebra k Q)) from
      map_sum (DirectSum.decomposeAddEquiv (grade k Q)) _ _]
    exact Finset.sum_congr rfl fun m _ ↦ DirectSum.decompose_of_mem (grade k Q) (hμ m _ (d m).2)
  rw [hsum]; refine Submodule.sum_mem _ fun m hm ↦ ?_
  by_cases hmn : m = n
  · subst hmn; exact (d m).2
  · have hval := congrArg (fun z : ⨁ i, grade k Q i ↦
      ((DFinsupp.evalAddMonoidHom m z : grade k Q m) : pathAlgebra k Q))
      ((DirectSum.decompose_of_mem (grade k Q) hy).symm.trans hdec)
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single m] at hval
    · change ((DirectSum.of (fun i ↦ grade k Q i) n ⟨y, hy⟩ m : grade k Q m) : pathAlgebra k Q) =
        ((DirectSum.of (fun i ↦ grade k Q i) m ⟨μ (d m : pathAlgebra k Q), hμ m _ (d m).2⟩ m :
          grade k Q m) : pathAlgebra k Q) at hval
      rw [DirectSum.of_eq_of_ne _ _ _ hmn, Submodule.coe_zero, DirectSum.of_eq_same] at hval
      rw [μ.injective (hval.symm.trans (map_zero μ).symm)]; exact Submodule.zero_mem _
    · intro i _ him
      change ((DirectSum.of (fun j ↦ grade k Q j) i ⟨μ (d i : pathAlgebra k Q), hμ i _ (d i).2⟩ m :
        grade k Q m) : pathAlgebra k Q) = 0
      rw [DirectSum.of_eq_of_ne _ _ _ him.symm, Submodule.coe_zero]
    · exact fun hnm ↦ absurd hm hnm

theorem IsGradedPathAlgAut.map_mem_iff {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ : IsGradedPathAlgAut μ) {n : ℕ} {x : pathAlgebra k Q} :
    μ x ∈ grade k Q n ↔ x ∈ grade k Q n :=
  ⟨fun hx ↦ by simpa only [AlgEquiv.symm_apply_apply] using hμ.symm n (μ x) hx, hμ n x⟩

theorem isGradedPathAlgAut_of_vertexIdempotent_ofArrow {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hv : ∀ v : Q, μ (vertexIdempotent k v) ∈ grade k Q 0)
    (ha : ∀ a : TotalArrow Q, μ (ofArrow a.2.2) ∈ grade k Q 1) : IsGradedPathAlgAut μ :=
  fun _ _ hx ↦ grade_lin_eq (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1)
    (fun p hp ↦ by
      clear hx; subst hp
      induction p with
      | nil => rw [← vertexIdempotent_eq_ofPath]; exact hv _
      | @cons b c p e ih =>
        rw [← ofArrow_mul_ofPath, map_mul, _root_.Quiver.Path.length_cons, Nat.add_comm]
        exact grade_mul_grade_le 1 p.length (Submodule.mul_mem_mul (ha ⟨b, c, e⟩) ih)) hx

/-- A graded path-algebra automorphism `μ` is **vertex-permuting** along `σ : Q ≃ Q` if
`μ (e_v) = e_{σ v}` for every vertex `v`. -/
def IsVertexPermutingAut (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (σ : Q ≃ Q) : Prop :=
  IsGradedPathAlgAut μ ∧ ∀ v : Q, μ (vertexIdempotent k v) = vertexIdempotent k (σ v)

theorem isVertexPermutingAut_def (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (σ : Q ≃ Q) :
    IsVertexPermutingAut μ σ ↔
      IsGradedPathAlgAut μ ∧ ∀ v : Q, μ (vertexIdempotent k v) = vertexIdempotent k (σ v) := Iff.rfl

theorem IsVertexPermutingAut.symm {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} {σ : Q ≃ Q}
    (h : IsVertexPermutingAut μ σ) : IsVertexPermutingAut μ.symm σ.symm :=
  ⟨h.1.symm, fun v ↦ μ.injective <| by
    rw [AlgEquiv.apply_symm_apply, h.2 (σ.symm v), Equiv.apply_symm_apply]⟩

theorem IsVertexPermutingAut.map_ofArrow_corner {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    {σ : Q ≃ Q} (h : IsVertexPermutingAut μ σ) {s t : Q} (a : s ⟶ t) :
    vertexIdempotent k (σ t) * μ (ofArrow a) * vertexIdempotent k (σ s) = μ (ofArrow a) := by
  rw [← h.2 t, ← h.2 s, ← map_mul, ← map_mul, vertexIdempotent_mul_ofArrow_self,
    ofArrow_mul_vertexIdempotent_self]

/-- **Unit arrow rescaling automorphism**: multiplying each arrow `e` by `c e : kˣ` defines a
graded `k`-algebra automorphism of `pathAlgebra k Q` fixing every vertex idempotent. -/
noncomputable def rescaleAlgEquiv (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ) :
    pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q :=
  AlgEquiv.ofAlgHom (rescale (fun _ _ e ↦ (c e : k)))
    (rescale (fun _ _ e ↦ (((c e)⁻¹ : kˣ) : k)))
    (by rw [rescale_comp_rescale]
        exact (rescale_congr _ _ fun _ _ e ↦ Units.mul_inv (c e)).trans rescale_one)
    (by rw [rescale_comp_rescale]
        exact (rescale_congr _ _ fun _ _ e ↦ Units.inv_mul (c e)).trans rescale_one)

@[simp, grind =] theorem rescaleAlgEquiv_apply (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ)
    (x : pathAlgebra k Q) : rescaleAlgEquiv c x = rescale (fun _ _ e ↦ (c e : k)) x := by rfl

@[simp, grind =] theorem rescaleAlgEquiv_symm_apply (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ)
    (x : pathAlgebra k Q) :
    (rescaleAlgEquiv c).symm x = rescale (fun _ _ e ↦ (((c e)⁻¹ : kˣ) : k)) x := by rfl

@[grind =] theorem rescaleAlgEquiv_vertexIdempotent (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ)
    (v : Q) : rescaleAlgEquiv c (vertexIdempotent k v) = vertexIdempotent k v := by
  rw [rescaleAlgEquiv_apply, rescale_vertexIdempotent]

theorem rescaleAlgEquiv_ofArrow (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ) {a b : Q} (e : a ⟶ b) :
    rescaleAlgEquiv c (ofArrow e) = (c e : k) • ofArrow e := by
  rw [rescaleAlgEquiv_apply, rescale_ofArrow]

theorem rescaleAlgEquiv_symm_ofArrow (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ) {a b : Q} (e : a ⟶ b) :
    (rescaleAlgEquiv c).symm (ofArrow e) = (((c e)⁻¹ : kˣ) : k) • ofArrow e := by
  rw [rescaleAlgEquiv_symm_apply, rescale_ofArrow]

theorem isVertexPermutingAut_rescaleAlgEquiv (c : ∀ ⦃a b : Q⦄, (a ⟶ b) → kˣ) :
    IsVertexPermutingAut (rescaleAlgEquiv c) (Equiv.refl Q) :=
  ⟨fun _ _ hx ↦ by rw [rescaleAlgEquiv_apply]; exact rescale_mem_grade _ hx,
    fun v ↦ rescaleAlgEquiv_vertexIdempotent c v⟩
end GradedAut

/-! ### Twisted cyclic shift and twisted superpotentials -/
section CyclicShift
variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q] [Finite Q]

/-- The **`μ`-twisted cyclic shift** of degree `e`: sends `q * a` of length `e ≥ 1` with first
arrow `a` to `μ (ofArrow a) * ofPath q`, `e_v ↦ μ (e_v)` for `e = 0`, and `0` on length `≠ e`. -/
noncomputable def cyclicShift (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (e : ℕ) :
    pathAlgebra k Q →ₗ[k] pathAlgebra k Q :=
  liftLinear k fun x ↦
    if x.2.2.length = e then
      match pathFirstArrowEquiv x.1 x.2.1 x.2.2 with
      | Sum.inl _ => μ (vertexIdempotent k x.1)
      | Sum.inr ⟨b, a, q⟩ => μ (ofArrow a) * ofPath ⟨b, x.2.1, q⟩
    else 0

variable {k Q}
theorem cyclicShift_ofPath (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (e : ℕ)
    (x : Quiver.TotalPath Q) :
    cyclicShift k Q μ e (ofPath x) =
      if x.2.2.length = e then
        match pathFirstArrowEquiv x.1 x.2.1 x.2.2 with
        | Sum.inl _ => μ (vertexIdempotent k x.1)
        | Sum.inr ⟨b, a, q⟩ => μ (ofArrow a) * ofPath ⟨b, x.2.1, q⟩
      else 0 := liftLinear_ofPath k _ x

@[simp, grind =] theorem cyclicShift_ofPath_of_length_ne (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q)
    {e : ℕ} {x : Quiver.TotalPath Q} (h : x.2.2.length ≠ e) :
    cyclicShift k Q μ e (ofPath x) = 0 := by rw [cyclicShift_ofPath, ite_eq_right h]

@[simp, grind =] theorem cyclicShift_zero_vertexIdempotent
    (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (v : Q) :
    cyclicShift k Q μ 0 (vertexIdempotent k v) = μ (vertexIdempotent k v) := by
  rw [vertexIdempotent_eq_ofPath, cyclicShift_ofPath]; simp [vertexIdempotent_eq_ofPath]

@[simp, grind =] theorem cyclicShift_succ_vertexIdempotent
    (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (n : ℕ) (v : Q) :
    cyclicShift k Q μ (n + 1) (vertexIdempotent k v) = 0 := by
  rw [vertexIdempotent_eq_ofPath]; exact cyclicShift_ofPath_of_length_ne μ (by simp)

@[simp, grind =] theorem cyclicShift_ofPath_toPath_comp (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q)
    {n : ℕ} {s b t : Q} (a : s ⟶ b) (q : _root_.Quiver.Path b t) (hq : q.length = n) :
    cyclicShift k Q μ (n + 1) (ofPath ⟨s, t, a.toPath.comp q⟩) =
      μ (ofArrow a) * ofPath ⟨b, t, q⟩ := by
  have hlen : (a.toPath.comp q).length = n + 1 := by
    rw [_root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath, _root_.Quiver.Path.length_cons,
      _root_.Quiver.Path.length_nil, hq, Nat.add_comm]
  rw [cyclicShift_ofPath, ite_eq_left hlen, pathFirstArrowEquiv_toPath_comp]

theorem cyclicShift_mul_ofArrow_of_mem_grade (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) {n : ℕ}
    {y : pathAlgebra k Q} (hy : y ∈ grade k Q n) {s b : Q} (a : s ⟶ b) :
    cyclicShift k Q μ (n + 1) (y * ofArrow a) = μ (ofArrow a) * (y * vertexIdempotent k b) :=
  grade_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [add_mul, map_add, mul_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [smul_mul_assoc, map_smul, mul_smul_comm, h1])
    (fun {s' _} q hq ↦ by
      by_cases hs' : s' = b
      · subst hs'; rw [ofArrow_eq_ofPath a, ofPath_mul_ofPath_of_comp,
          cyclicShift_ofPath_toPath_comp μ a q hq, ofPath_mul_vertexIdempotent, ofArrow_eq_ofPath]
      · rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (Ne.symm hs'), map_zero,
          ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm hs'), mul_zero]) hy

theorem cyclicShift_mul_vertexIdempotent_eq (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q)
    {e : ℕ} (he : 1 ≤ e) (x : pathAlgebra k Q) (v : Q) :
    μ (vertexIdempotent k v) * (cyclicShift k Q μ e x * vertexIdempotent k v) =
      cyclicShift k Q μ e x * vertexIdempotent k v :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, add_mul, mul_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, smul_mul_assoc, mul_smul_comm, h1])
    (fun p ↦ path_cases_first
      (fun _ ↦ by rw [cyclicShift_ofPath_of_length_ne μ (by simp; omega)]; simp)
      (fun {_ b _} a q ↦ by
        rw [cyclicShift_ofPath, pathFirstArrowEquiv_toPath_comp]; split_ifs
        · by_cases hvb : v = b
          · subst hvb; rw [mul_assoc, ofPath_mul_vertexIdempotent, ← mul_assoc, ← map_mul,
              vertexIdempotent_mul_ofArrow_self]
          · rw [mul_assoc, ofPath_mul_vertexIdempotent_of_ne _ hvb, mul_zero, mul_zero]
        · simp) p) x

theorem cyclicShift_mem_grade {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ : IsGradedPathAlgAut μ) (e : ℕ) (x : pathAlgebra k Q) :
    cyclicShift k Q μ e x ∈ grade k Q e :=
  ofPath_lin_eq (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1)
    (fun p ↦ path_cases_first
      (fun s ↦ by
        rw [cyclicShift_ofPath, pathFirstArrowEquiv_nil]; split_ifs with h
        · rw [_root_.Quiver.Path.length_nil] at h; subst h
          exact hμ 0 _ (vertexIdempotent_mem_grade_zero s)
        · exact Submodule.zero_mem _)
      (fun {_ b t} a q ↦ by
        rw [cyclicShift_ofPath, pathFirstArrowEquiv_toPath_comp]; split_ifs with h
        · rw [← h, _root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath,
            _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil]
          exact grade_mul_grade_le 1 q.length
            (Submodule.mul_mem_mul (hμ 1 _ (ofArrow_mem_grade_one a)) (ofPath_mem_grade ⟨b, t, q⟩))
        · exact Submodule.zero_mem _) p) x
end CyclicShift

section TwistedSuperpotential
variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A **`μ`-twisted superpotential** of degree `e` is `ω ∈ grade k Q e` with
`cyclicShift k Q μ e ω = (-1 : k) ^ (e - 1) • ω`. -/
def IsTwistedSuperpotential (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (e : ℕ)
    (ω : pathAlgebra k Q) : Prop :=
  ω ∈ grade k Q e ∧ cyclicShift k Q μ e ω = (-1 : k) ^ (e - 1) • ω

theorem isTwistedSuperpotential_def (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (e : ℕ)
    (ω : pathAlgebra k Q) :
    IsTwistedSuperpotential μ e ω ↔
      ω ∈ grade k Q e ∧ cyclicShift k Q μ e ω = (-1 : k) ^ (e - 1) • ω := Iff.rfl

/-- Every `μ`-twisted superpotential of positive degree satisfies `μ (e_v) * ω = ω * e_v`. -/
theorem IsTwistedSuperpotential.map_vertexIdempotent_mul_eq
    {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} {e : ℕ} (he : 1 ≤ e) {ω : pathAlgebra k Q}
    (hω : IsTwistedSuperpotential μ e ω) (v : Q) :
    μ (vertexIdempotent k v) * ω = ω * vertexIdempotent k v := by
  let _ := Fintype.ofFinite Q
  have hdiag (u : Q) :
      μ (vertexIdempotent k u) * (ω * vertexIdempotent k u) = ω * vertexIdempotent k u := by
    have h1 := cyclicShift_mul_vertexIdempotent_eq μ he ω u
    rw [hω.2, smul_mul_assoc, mul_smul_comm] at h1
    simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using
      congrArg (fun z : pathAlgebra k Q ↦ (-1 : k) ^ (e - 1) • z) h1
  calc
    μ (vertexIdempotent k v) * ω
      = ∑ u : Q, μ (vertexIdempotent k v) * (ω * vertexIdempotent k u) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← one_def, mul_one]
    _ = ∑ u : Q, μ (vertexIdempotent k v * vertexIdempotent k u) * (ω * vertexIdempotent k u) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [map_mul, mul_assoc, hdiag u]
    _ = μ (vertexIdempotent k v * vertexIdempotent k v) * (ω * vertexIdempotent k v) := by
          classical
          exact Finset.sum_eq_single v
            (fun u _ huv ↦ by
              rw [vertexIdempotent_mul_vertexIdempotent_of_ne huv.symm, map_zero, zero_mul])
            (fun hv ↦ absurd (Finset.mem_univ v) hv)
    _ = ω * vertexIdempotent k v := by rw [vertexIdempotent_mul_self, hdiag v]

theorem IsTwistedSuperpotential.vertexIdempotent_mul_mul_eq
    {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} {σ : Q ≃ Q}
    (hμ : IsVertexPermutingAut μ σ) {e : ℕ} (he : 1 ≤ e) {ω : pathAlgebra k Q}
    (hω : IsTwistedSuperpotential μ e ω) (v : Q) :
    vertexIdempotent k (σ v) * ω * vertexIdempotent k v = ω * vertexIdempotent k v := by
  rw [← hμ.2 v, hω.map_vertexIdempotent_mul_eq he v, mul_assoc, vertexIdempotent_mul_self]
end TwistedSuperpotential

/-! ### Truncated left and right arrow derivations -/
section TruncDeriv
variable (k : Type w) [CommSemiring k] {Q : Type u} [Quiver.{v} Q]

/-- **Left truncated arrow derivation** `∂^L_a` (`a : s ⟶ t`): strips the last arrow `b` from
`p.cons b` if `b = a`, else returns `0`. -/
noncomputable def leftTruncDeriv {s t : Q} (a : s ⟶ t) :
    pathAlgebra k Q →ₗ[k] pathAlgebra k Q :=
  liftLinear k fun x ↦
    match x with
    | ⟨_, _, .nil⟩ => 0
    | ⟨u, v, .cons (b := m) p' b⟩ =>
      @ite _ ((⟨m, v, b⟩ : TotalArrow Q) = ⟨s, t, a⟩) (Classical.propDecidable _)
        (ofPath ⟨u, m, p'⟩) 0

/-- **Right truncated arrow derivation** `∂^R_a` (`a : s ⟶ t`): strips the first arrow `b` from
`b.toPath.comp q` if `b = a`, else returns `0`. -/
noncomputable def rightTruncDeriv {s t : Q} (a : s ⟶ t) :
    pathAlgebra k Q →ₗ[k] pathAlgebra k Q :=
  liftLinear k fun x ↦
    match pathFirstArrowEquiv x.1 x.2.1 x.2.2 with
    | Sum.inl _ => 0
    | Sum.inr ⟨m, b, q⟩ =>
      @ite _ ((⟨x.1, m, b⟩ : TotalArrow Q) = ⟨s, t, a⟩) (Classical.propDecidable _)
        (ofPath ⟨m, x.2.1, q⟩) 0

@[simp, grind =] theorem leftTruncDeriv_ofPath_nil {s t : Q} (a : s ⟶ t) (v : Q) :
    leftTruncDeriv k a (ofPath ⟨v, v, _root_.Quiver.Path.nil⟩) = 0 := liftLinear_ofPath k _ _

@[simp, grind =] theorem leftTruncDeriv_vertexIdempotent {s t : Q} (a : s ⟶ t) (v : Q) :
    leftTruncDeriv k a (vertexIdempotent k v) = 0 := by
  rw [vertexIdempotent_eq_ofPath]; exact leftTruncDeriv_ofPath_nil k a v

theorem leftTruncDeriv_ofPath_cons {s t u m v : Q} (a : s ⟶ t) (p : _root_.Quiver.Path u m)
    (b : m ⟶ v) : leftTruncDeriv k a (ofPath ⟨u, v, p.cons b⟩) =
      @ite _ ((⟨m, v, b⟩ : TotalArrow Q) = ⟨s, t, a⟩) (Classical.propDecidable _)
        (ofPath ⟨u, m, p⟩) 0 := liftLinear_ofPath k _ ⟨u, v, p.cons b⟩

@[simp, grind =] theorem leftTruncDeriv_ofPath_cons_self {s t u : Q} (a : s ⟶ t)
    (p : _root_.Quiver.Path u s) :
    leftTruncDeriv k a (ofPath ⟨u, t, p.cons a⟩) = ofPath ⟨u, s, p⟩ := by
  rw [leftTruncDeriv_ofPath_cons, ite_eq_left rfl]

@[grind =] theorem leftTruncDeriv_ofArrow_mul_self {s t : Q} (a : s ⟶ t)
    (x : pathAlgebra k Q) : leftTruncDeriv k a (ofArrow a * x) = vertexIdempotent k s * x :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [mul_add, map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [mul_smul_comm, map_smul, h1]) (fun {_ v} q ↦ by
      by_cases hv : v = s
      · subst hv
        rw [ofArrow_mul_ofPath, leftTruncDeriv_ofPath_cons_self, vertexIdempotent_mul_ofPath]
      · rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable hv, map_zero,
          vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hv)]) x

theorem leftTruncDeriv_ofArrow_mul_of_ne {s t s' t' : Q} (a : s ⟶ t) (b : s' ⟶ t')
    (h : (⟨s', t', b⟩ : TotalArrow Q) ≠ ⟨s, t, a⟩) (x : pathAlgebra k Q) :
    leftTruncDeriv k a (ofArrow b * x) = 0 :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [mul_add, map_add, h1, h2, add_zero])
    (fun _ _ h1 ↦ by simp only [mul_smul_comm, map_smul, h1, smul_zero]) (fun {_ v} q ↦ by
      by_cases hv : v = s'
      · subst hv; rw [ofArrow_mul_ofPath, leftTruncDeriv_ofPath_cons, ite_eq_right h]
      · rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable hv, map_zero]) x

@[grind =] theorem leftTruncDeriv_ofArrow_self {s t : Q} (a : s ⟶ t) :
    leftTruncDeriv k a (ofArrow a) = vertexIdempotent k s := by
  simpa only [ofArrow_mul_vertexIdempotent_self, vertexIdempotent_mul_self] using
    leftTruncDeriv_ofArrow_mul_self k a (vertexIdempotent k s)

theorem leftTruncDeriv_ofArrow_of_ne {s t s' t' : Q} (a : s ⟶ t) (b : s' ⟶ t')
    (h : (⟨s', t', b⟩ : TotalArrow Q) ≠ ⟨s, t, a⟩) : leftTruncDeriv k a (ofArrow b) = 0 := by
  simpa only [ofArrow_mul_vertexIdempotent_self] using
    leftTruncDeriv_ofArrow_mul_of_ne k a b h (vertexIdempotent k s')

@[simp, grind =] theorem vertexIdempotent_mul_leftTruncDeriv {s t : Q} (a : s ⟶ t)
    (x : pathAlgebra k Q) : vertexIdempotent k s * leftTruncDeriv k a x = leftTruncDeriv k a x :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, mul_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, mul_smul_comm, h1]) (fun q ↦ by
      cases q with
      | nil => rw [leftTruncDeriv_ofPath_nil, mul_zero]
      | cons p' b =>
        rw [leftTruncDeriv_ofPath_cons]; split_ifs with h
        · obtain ⟨rfl, -⟩ := totalArrow_inj h; exact vertexIdempotent_mul_ofPath p'
        · rw [mul_zero]) x

@[simp, grind =] theorem leftTruncDeriv_mul_vertexIdempotent {s t : Q} (a : s ⟶ t)
    (x : pathAlgebra k Q) (v : Q) :
    leftTruncDeriv k a (x * vertexIdempotent k v) = leftTruncDeriv k a x * vertexIdempotent k v :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [add_mul, map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [smul_mul_assoc, map_smul, h1]) (fun {u _} q ↦ by
      by_cases hvu : v = u
      · subst hvu; rw [ofPath_mul_vertexIdempotent]; cases q with
        | nil => rw [leftTruncDeriv_ofPath_nil, zero_mul]
        | cons _ _ =>
          rw [leftTruncDeriv_ofPath_cons]; split_ifs <;> simp [ofPath_mul_vertexIdempotent]
      · rw [ofPath_mul_vertexIdempotent_of_ne _ hvu, map_zero]; cases q with
        | nil => rw [leftTruncDeriv_ofPath_nil, zero_mul]
        | cons _ _ =>
          rw [leftTruncDeriv_ofPath_cons]; split_ifs
          · rw [ofPath_mul_vertexIdempotent_of_ne _ hvu]
          · rw [zero_mul]) x

theorem leftTruncDeriv_mul_of_mem_grade_succ {s t : Q} (a : s ⟶ t) {n : ℕ}
    {x : pathAlgebra k Q} (hx : x ∈ grade k Q (n + 1)) (y : pathAlgebra k Q) :
    leftTruncDeriv k a (x * y) = leftTruncDeriv k a x * y :=
  grade_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [add_mul, map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [smul_mul_assoc, map_smul, h1]) (fun {s' t'} p hp ↦ by
      cases p with
      | nil => simp at hp
      | @cons m _ p' b =>
        rw [← ofArrow_mul_ofPath, mul_assoc]
        by_cases hba : (⟨m, t', b⟩ : TotalArrow Q) = ⟨s, t, a⟩
        · obtain ⟨rfl, rfl, h⟩ := totalArrow_inj hba; obtain rfl := eq_of_heq h
          rw [leftTruncDeriv_ofArrow_mul_self, leftTruncDeriv_ofArrow_mul_self, mul_assoc]
        · rw [leftTruncDeriv_ofArrow_mul_of_ne k a b hba,
            leftTruncDeriv_ofArrow_mul_of_ne k a b hba, zero_mul]) hx

theorem leftTruncDeriv_mem_grade {s t : Q} (a : s ⟶ t) {e : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q e) : leftTruncDeriv k a x ∈ grade k Q (e - 1) :=
  grade_lin_eq (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) (fun p hp ↦ by
      cases p with
      | nil => rw [leftTruncDeriv_ofPath_nil]; exact Submodule.zero_mem _
      | cons _ _ =>
        rw [leftTruncDeriv_ofPath_cons]; split_ifs
        · exact ofPath_mem_grade_of_length
            (by dsimp only; rw [← hp, _root_.Quiver.Path.length_cons]; omega)
        · exact Submodule.zero_mem _) hx

@[simp, grind =] theorem rightTruncDeriv_ofPath_nil {s t : Q} (a : s ⟶ t) (v : Q) :
    rightTruncDeriv k a (ofPath ⟨v, v, _root_.Quiver.Path.nil⟩) = 0 := by
  rw [rightTruncDeriv, liftLinear_ofPath, pathFirstArrowEquiv_nil]

@[simp, grind =] theorem rightTruncDeriv_vertexIdempotent {s t : Q} (a : s ⟶ t) (v : Q) :
    rightTruncDeriv k a (vertexIdempotent k v) = 0 := by
  rw [vertexIdempotent_eq_ofPath]; exact rightTruncDeriv_ofPath_nil k a v

theorem rightTruncDeriv_ofPath_toPath_comp {s t u m v : Q} (a : s ⟶ t) (b : u ⟶ m)
    (q : _root_.Quiver.Path m v) : rightTruncDeriv k a (ofPath ⟨u, v, b.toPath.comp q⟩) =
      @ite _ ((⟨u, m, b⟩ : TotalArrow Q) = ⟨s, t, a⟩) (Classical.propDecidable _)
        (ofPath ⟨m, v, q⟩) 0 := by
  rw [rightTruncDeriv, liftLinear_ofPath, pathFirstArrowEquiv_toPath_comp]

@[simp, grind =] theorem rightTruncDeriv_ofPath_toPath_comp_self {s t v : Q} (a : s ⟶ t)
    (q : _root_.Quiver.Path t v) :
    rightTruncDeriv k a (ofPath ⟨s, v, a.toPath.comp q⟩) = ofPath ⟨t, v, q⟩ := by
  rw [rightTruncDeriv_ofPath_toPath_comp, ite_eq_left rfl]

@[grind =] theorem rightTruncDeriv_mul_ofArrow_self {s t : Q} (a : s ⟶ t)
    (x : pathAlgebra k Q) : rightTruncDeriv k a (x * ofArrow a) = x * vertexIdempotent k t :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [add_mul, map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [smul_mul_assoc, map_smul, h1]) (fun {u _} q ↦ by
      by_cases hu : u = t
      · subst hu; rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp,
          rightTruncDeriv_ofPath_toPath_comp_self, ofPath_mul_vertexIdempotent]
      · rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (Ne.symm hu), map_zero,
          ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm hu)]) x

theorem rightTruncDeriv_mul_ofArrow_of_ne {s t s' t' : Q} (a : s ⟶ t) (b : s' ⟶ t')
    (h : (⟨s', t', b⟩ : TotalArrow Q) ≠ ⟨s, t, a⟩) (x : pathAlgebra k Q) :
    rightTruncDeriv k a (x * ofArrow b) = 0 :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [add_mul, map_add, h1, h2, add_zero])
    (fun _ _ h1 ↦ by simp only [smul_mul_assoc, map_smul, h1, smul_zero]) (fun {u _} q ↦ by
      by_cases hu : u = t'
      · subst hu; rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp,
          rightTruncDeriv_ofPath_toPath_comp, ite_eq_right h]
      · rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable (Ne.symm hu), map_zero]) x

@[grind =] theorem rightTruncDeriv_ofArrow_self {s t : Q} (a : s ⟶ t) :
    rightTruncDeriv k a (ofArrow a) = vertexIdempotent k t := by
  simpa only [vertexIdempotent_mul_ofArrow_self, vertexIdempotent_mul_self] using
    rightTruncDeriv_mul_ofArrow_self k a (vertexIdempotent k t)

theorem rightTruncDeriv_ofArrow_of_ne {s t s' t' : Q} (a : s ⟶ t) (b : s' ⟶ t')
    (h : (⟨s', t', b⟩ : TotalArrow Q) ≠ ⟨s, t, a⟩) : rightTruncDeriv k a (ofArrow b) = 0 := by
  simpa only [vertexIdempotent_mul_ofArrow_self] using
    rightTruncDeriv_mul_ofArrow_of_ne k a b h (vertexIdempotent k t')

@[simp, grind =] theorem rightTruncDeriv_mul_vertexIdempotent {s t : Q} (a : s ⟶ t)
    (x : pathAlgebra k Q) : rightTruncDeriv k a x * vertexIdempotent k t = rightTruncDeriv k a x :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, add_mul, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, smul_mul_assoc, h1]) (fun p ↦ path_cases_first
      (fun _ ↦ by rw [rightTruncDeriv_ofPath_nil, zero_mul]) (fun b q' ↦ by
        rw [rightTruncDeriv_ofPath_toPath_comp]; split_ifs with h
        · obtain ⟨-, rfl, -⟩ := totalArrow_inj h; exact ofPath_mul_vertexIdempotent q'
        · rw [zero_mul]) p) x

@[simp, grind =] theorem rightTruncDeriv_mul_vertexIdempotent_self {s t : Q} (a : s ⟶ t)
    (x : pathAlgebra k Q) :
    rightTruncDeriv k a (x * vertexIdempotent k s) = rightTruncDeriv k a x :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [add_mul, map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [smul_mul_assoc, map_smul, h1]) (fun {u _} p ↦ by
      by_cases hu : s = u
      · subst hu; rw [ofPath_mul_vertexIdempotent]
      · rw [ofPath_mul_vertexIdempotent_of_ne _ hu, map_zero]
        induction p using path_cases_first with
        | hnil _ => exact (rightTruncDeriv_ofPath_nil k a _).symm
        | hcons b q' =>
          rw [rightTruncDeriv_ofPath_toPath_comp, ite_eq_right]
          exact fun h ↦ hu (totalArrow_inj h).1.symm) x

theorem rightTruncDeriv_mul_of_mem_grade_succ {s t : Q} (a : s ⟶ t) {n : ℕ}
    (x : pathAlgebra k Q) {y : pathAlgebra k Q} (hy : y ∈ grade k Q (n + 1)) :
    rightTruncDeriv k a (x * y) = x * rightTruncDeriv k a y :=
  grade_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [mul_add, map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [mul_smul_comm, map_smul, h1]) (fun p hp ↦ by
      induction p using path_cases_first with
      | hnil _ => simp at hp
      | @hcons s' m _ b q =>
        rw [← ofPath_mul_ofPath_of_comp, ← ofArrow_eq_ofPath, ← mul_assoc]
        by_cases hba : (⟨s', m, b⟩ : TotalArrow Q) = ⟨s, t, a⟩
        · obtain ⟨rfl, rfl, h⟩ := totalArrow_inj hba; obtain rfl := eq_of_heq h
          rw [rightTruncDeriv_mul_ofArrow_self, rightTruncDeriv_mul_ofArrow_self, mul_assoc]
        · rw [rightTruncDeriv_mul_ofArrow_of_ne k a b hba,
            rightTruncDeriv_mul_ofArrow_of_ne k a b hba, mul_zero]) hy

theorem rightTruncDeriv_mem_grade {s t : Q} (a : s ⟶ t) {e : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q e) : rightTruncDeriv k a x ∈ grade k Q (e - 1) :=
  grade_lin_eq (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) (fun p hp ↦ by
      induction p using path_cases_first with
      | hnil _ => rw [rightTruncDeriv_ofPath_nil]; exact Submodule.zero_mem _
      | hcons b q =>
        rw [rightTruncDeriv_ofPath_toPath_comp]; split_ifs
        · exact ofPath_mem_grade_of_length (by
            dsimp only; rw [← hp, _root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath,
              _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil]; omega)
        · exact Submodule.zero_mem _) hx

/-- **Commutativity of left and right truncated arrow derivations**:
`∂^R_a (∂^L_b x) = ∂^L_b (∂^R_a x)`. -/
theorem leftTruncDeriv_rightTruncDeriv_comm {s₁ t₁ s₂ t₂ : Q} (a : s₁ ⟶ t₁) (b : s₂ ⟶ t₂)
    (x : pathAlgebra k Q) :
    rightTruncDeriv k a (leftTruncDeriv k b x) = leftTruncDeriv k b (rightTruncDeriv k a x) :=
  ofPath_lin_eq (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, h1]) (fun p ↦ path_cases_first
      (fun _ ↦ by rw [leftTruncDeriv_ofPath_nil, rightTruncDeriv_ofPath_nil, map_zero, map_zero])
      (fun {u v _} c₁ q₁ ↦ by
        cases q₁ with
        | nil =>
          rw [_root_.Quiver.Path.comp_nil, _root_.Quiver.Hom.toPath, leftTruncDeriv_ofPath_cons]
          have hnil : rightTruncDeriv k a (ofPath ⟨u, v, _root_.Quiver.Path.nil.cons c₁⟩) =
              @ite _ ((⟨u, v, c₁⟩ : TotalArrow Q) = ⟨s₁, t₁, a⟩) (Classical.propDecidable _)
                (vertexIdempotent k v) 0 := by
            simpa only [_root_.Quiver.Path.comp_nil, _root_.Quiver.Hom.toPath,
              ← vertexIdempotent_eq_ofPath] using
              rightTruncDeriv_ofPath_toPath_comp k a c₁ _root_.Quiver.Path.nil
          rw [hnil]; split_ifs <;> simp
        | cons q₂ c₂ =>
          rw [_root_.Quiver.Path.comp_cons, leftTruncDeriv_ofPath_cons,
            ← _root_.Quiver.Path.comp_cons, rightTruncDeriv_ofPath_toPath_comp]
          split_ifs with hb ha
          · rw [rightTruncDeriv_ofPath_toPath_comp, ite_eq_left ha, leftTruncDeriv_ofPath_cons,
              ite_eq_left hb]
          · rw [rightTruncDeriv_ofPath_toPath_comp, ite_eq_right ha, map_zero]
          · rw [map_zero, leftTruncDeriv_ofPath_cons, ite_eq_right hb]
          · rw [map_zero, map_zero]) p) x

section Decomp
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- **Localized left-arrow decomposition**: `∑_{z ∈ InArrow Q v} z * ∂^L_z(x) = e_v * x`. -/
theorem sum_inArrow_mul_leftTruncDeriv {n : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q (n + 1)) (v : Q) :
    ∑ z : InArrow Q v, ofArrow z.2 * leftTruncDeriv k z.2 x = vertexIdempotent k v * x := by
  classical
  exact grade_lin_eq (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, mul_add, Finset.sum_add_distrib, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, mul_smul_comm, ← Finset.smul_sum, h1])
    (fun {s t} p hp ↦ by
      cases p with
      | nil => simp at hp
      | @cons m _ p' b =>
        by_cases htv : t = v
        · subst htv
          rw [vertexIdempotent_mul_ofPath, Finset.sum_eq_single (⟨m, b⟩ : InArrow Q t)]
          · rw [leftTruncDeriv_ofPath_cons_self, ofArrow_mul_ofPath]
          · intro z _ hz; rw [leftTruncDeriv_ofPath_cons, ite_eq_right, mul_zero]
            intro h; obtain ⟨rfl, -, h⟩ := totalArrow_inj h; obtain rfl := eq_of_heq h; exact hz rfl
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · rw [vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm htv)]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [leftTruncDeriv_ofPath_cons, ite_eq_right, mul_zero]
          exact fun h ↦ htv (totalArrow_inj h).2.1) hx

/-- **Fundamental left-arrow decomposition**: `∑_{a ∈ TotalArrow Q} a * ∂^L_a(x) = x`. -/
theorem sum_ofArrow_mul_leftTruncDeriv {n : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q (n + 1)) :
    ∑ a : TotalArrow Q, ofArrow a.2.2 * leftTruncDeriv k a.2.2 x = x := by
  have heq : (∑ a : TotalArrow Q, ofArrow a.2.2 * leftTruncDeriv k a.2.2 x) =
      ∑ v : Q, ∑ z : InArrow Q v, ofArrow z.2 * leftTruncDeriv k z.2 x := by
    rw [Fintype.sum_sigma]; conv_lhs => arg 2; ext s; rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦
      (Fintype.sum_sigma (fun z : InArrow Q v ↦ ofArrow z.2 * leftTruncDeriv k z.2 x)).symm
  rw [heq]; simp only [sum_inArrow_mul_leftTruncDeriv k hx, ← Finset.sum_mul, ← one_def, one_mul]

/-- **Localized right-arrow decomposition**: `∑_{a ∈ OutArrow Q v} ∂^R_a(x) * a = x * e_v`. -/
theorem sum_rightTruncDeriv_mul_outArrow {n : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q (n + 1)) (v : Q) :
    ∑ a : OutArrow Q v, rightTruncDeriv k a.2 x * ofArrow a.2 = x * vertexIdempotent k v := by
  classical
  exact grade_lin_eq (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, add_mul, Finset.sum_add_distrib, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, smul_mul_assoc, ← Finset.smul_sum, h1])
    (fun p hp ↦ by
      induction p using path_cases_first with
      | hnil _ => simp at hp
      | @hcons s m _ b q =>
        by_cases hsv : s = v
        · subst hsv
          rw [ofPath_mul_vertexIdempotent, Finset.sum_eq_single (⟨m, b⟩ : OutArrow Q s)]
          · rw [rightTruncDeriv_ofPath_toPath_comp_self, ofArrow_eq_ofPath,
              ofPath_mul_ofPath_of_comp]
          · intro a _ ha; rw [rightTruncDeriv_ofPath_toPath_comp, ite_eq_right, zero_mul]
            intro h; obtain ⟨-, rfl, h⟩ := totalArrow_inj h; obtain rfl := eq_of_heq h; exact ha rfl
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · rw [ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm hsv)]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [rightTruncDeriv_ofPath_toPath_comp, ite_eq_right, zero_mul]
          exact fun h ↦ hsv (totalArrow_inj h).1) hx

/-- **Fundamental right-arrow decomposition**: `∑_{a ∈ TotalArrow Q} ∂^R_a(x) * a = x`. -/
theorem sum_rightTruncDeriv_mul_ofArrow {n : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q (n + 1)) :
    ∑ a : TotalArrow Q, rightTruncDeriv k a.2.2 x * ofArrow a.2.2 = x := by
  rw [Fintype.sum_sigma]
  simp only [sum_rightTruncDeriv_mul_outArrow k hx, ← Finset.mul_sum, ← one_def, mul_one]
end Decomp
end TruncDeriv

/-! ### Left/right derivative relations and derivation-quotient algebras -/
section DerivationQuotient
variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q]

/-- The **derivation-quotient ideal** `I_L(ω)` generated by `{leftTruncDeriv k a ω | a}`. -/
noncomputable def derivationQuotientIdeal (ω : pathAlgebra k Q) : TwoSidedIdeal (pathAlgebra k Q) :=
  TwoSidedIdeal.span (Set.range fun a : TotalArrow Q ↦ leftTruncDeriv k a.2.2 ω)

theorem derivationQuotientIdeal_def (ω : pathAlgebra k Q) :
    derivationQuotientIdeal k Q ω =
      TwoSidedIdeal.span (Set.range fun a : TotalArrow Q ↦ leftTruncDeriv k a.2.2 ω) := by rfl

/-- The right-sided derivation-quotient ideal `I_R(ω)` generated by `{∂^R_a(ω) | a}`. -/
noncomputable def rightDerivationQuotientIdeal (ω : pathAlgebra k Q) :
    TwoSidedIdeal (pathAlgebra k Q) :=
  TwoSidedIdeal.span (Set.range fun a : TotalArrow Q ↦ rightTruncDeriv k a.2.2 ω)

theorem rightDerivationQuotientIdeal_def (ω : pathAlgebra k Q) :
    rightDerivationQuotientIdeal k Q ω =
      TwoSidedIdeal.span (Set.range fun a : TotalArrow Q ↦ rightTruncDeriv k a.2.2 ω) := by rfl

theorem leftTruncDeriv_mem_derivationQuotientIdeal (ω : pathAlgebra k Q) {s t : Q} (a : s ⟶ t) :
    leftTruncDeriv k a ω ∈ derivationQuotientIdeal k Q ω :=
  TwoSidedIdeal.subset_span ⟨⟨s, t, a⟩, rfl⟩

theorem rightTruncDeriv_mem_rightDerivationQuotientIdeal (ω : pathAlgebra k Q) {s t : Q}
    (a : s ⟶ t) : rightTruncDeriv k a ω ∈ rightDerivationQuotientIdeal k Q ω :=
  TwoSidedIdeal.subset_span ⟨⟨s, t, a⟩, rfl⟩

/-- The **derivation-quotient algebra** `D(Q, ω) = kQ / (∂^L_a(ω) | a ∈ Q₁)`. -/
noncomputable abbrev DerivationQuotient [Finite Q] (ω : pathAlgebra k Q) : Type _ :=
  pathAlgebra k Q ⧸ (derivationQuotientIdeal k Q ω).asIdeal

/-- Canonical quotient algebra homomorphism `pathAlgebra k Q →ₐ[k] DerivationQuotient k Q ω`. -/
noncomputable def mkDerivationQuotientAlgHom [Finite Q] (ω : pathAlgebra k Q) :
    pathAlgebra k Q →ₐ[k] DerivationQuotient k Q ω :=
  Ideal.Quotient.mkₐ k (derivationQuotientIdeal k Q ω).asIdeal

theorem mkDerivationQuotientAlgHom_def [Finite Q] (ω f : pathAlgebra k Q) :
    mkDerivationQuotientAlgHom k Q ω f =
      Ideal.Quotient.mk (derivationQuotientIdeal k Q ω).asIdeal f := by rfl

@[simp, grind =] theorem mkDerivationQuotientAlgHom_eq_zero_iff [Finite Q] (ω : pathAlgebra k Q)
    {f : pathAlgebra k Q} :
    mkDerivationQuotientAlgHom k Q ω f = 0 ↔ f ∈ derivationQuotientIdeal k Q ω := by
  rw [mkDerivationQuotientAlgHom_def, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]

@[simp, grind =] theorem mkDerivationQuotientAlgHom_leftTruncDeriv [Finite Q] (ω : pathAlgebra k Q)
    {s t : Q} (a : s ⟶ t) : mkDerivationQuotientAlgHom k Q ω (leftTruncDeriv k a ω) = 0 :=
  (mkDerivationQuotientAlgHom_eq_zero_iff k Q ω).2
    (leftTruncDeriv_mem_derivationQuotientIdeal k Q ω a)

/-- **Homogeneity of the derivation-quotient ideal** for homogeneous `ω ∈ grade k Q e`. -/
theorem isHomogeneous_derivationQuotientIdeal [Finite Q] {e : ℕ} {ω : pathAlgebra k Q}
    (hω : ω ∈ grade k Q e) : (derivationQuotientIdeal k Q ω).asIdeal.IsHomogeneous (grade k Q) :=
  TwoSidedIdeal.homogeneous_span _ fun _ ⟨a, hz⟩ ↦ hz ▸ ⟨e - 1, leftTruncDeriv_mem_grade k a.2.2 hω⟩

variable {k Q}
theorem cyclicShift_succ_eq_sum_mul_rightTruncDeriv [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) {n : ℕ} {x : pathAlgebra k Q}
    (hx : x ∈ grade k Q (n + 1)) :
    cyclicShift k Q μ (n + 1) x =
      ∑ b : TotalArrow Q, μ (ofArrow b.2.2) * rightTruncDeriv k b.2.2 x := by
  conv_lhs => rw [← sum_rightTruncDeriv_mul_ofArrow k hx]
  rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [cyclicShift_mul_ofArrow_of_mem_grade μ (by simpa using rightTruncDeriv_mem_grade k b.2.2 hx),
    rightTruncDeriv_mul_vertexIdempotent]

/-- **Left-in-terms-of-right derivative law**: `∂^L_a(ω) = (-1)^n • ∑ b, ∂^L_a(μ(b)) * ∂^R_b(ω)`. -/
theorem leftTruncDeriv_eq_sum_rightTruncDeriv_of_isTwistedSuperpotential
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ : ∀ b : TotalArrow Q, μ (ofArrow b.2.2) ∈ grade k Q 1)
    {n : ℕ} {ω : pathAlgebra k Q} (hω : IsTwistedSuperpotential μ (n + 1) ω) {s t : Q} (a : s ⟶ t) :
    leftTruncDeriv k a ω =
      (-1 : k) ^ n • ∑ b : TotalArrow Q,
        leftTruncDeriv k a (μ (ofArrow b.2.2)) * rightTruncDeriv k b.2.2 ω := by
  have h1 := congrArg (leftTruncDeriv k a)
    ((cyclicShift_succ_eq_sum_mul_rightTruncDeriv μ hω.1).symm.trans hω.2)
  rw [Nat.add_sub_cancel, map_smul, map_sum] at h1
  have h2 := congrArg (fun z : pathAlgebra k Q ↦ (-1 : k) ^ n • z) h1.symm
  simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h2
  rw [h2]; congr 1
  exact Finset.sum_congr rfl fun b _ ↦
    leftTruncDeriv_mul_of_mem_grade_succ k a (hμ b) (rightTruncDeriv k b.2.2 ω)

/-- **Right-in-terms-of-left derivative law**:
`∂^R_b(ω) = (-1)^n • ∑ a, μ(∂^L_b(μ⁻¹(a))) * ∂^L_a(ω)`. -/
theorem rightTruncDeriv_eq_sum_leftTruncDeriv_of_isTwistedSuperpotential
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ' : ∀ a : TotalArrow Q, μ.symm (ofArrow a.2.2) ∈ grade k Q 1)
    {n : ℕ} {ω : pathAlgebra k Q} (hω : IsTwistedSuperpotential μ (n + 1) ω) {s t : Q} (b : s ⟶ t) :
    rightTruncDeriv k b ω =
      (-1 : k) ^ n • ∑ a : TotalArrow Q,
        μ (leftTruncDeriv k b (μ.symm (ofArrow a.2.2))) * leftTruncDeriv k a.2.2 ω := by
  classical
  have hshift : (-1 : k) ^ n • μ.symm ω =
      ∑ c : TotalArrow Q, ofArrow c.2.2 * μ.symm (rightTruncDeriv k c.2.2 ω) := by
    have h0 := congrArg μ.symm
      (hω.2.symm.trans (cyclicShift_succ_eq_sum_mul_rightTruncDeriv μ hω.1))
    rw [Nat.add_sub_cancel, map_smul, map_sum] at h0
    exact h0.trans (Finset.sum_congr rfl fun c _ ↦ by rw [map_mul, AlgEquiv.symm_apply_apply])
  have hstep1 : leftTruncDeriv k b ((-1 : k) ^ n • μ.symm ω) = μ.symm (rightTruncDeriv k b ω) := by
    rw [hshift, map_sum, Finset.sum_eq_single (⟨s, t, b⟩ : TotalArrow Q)]
    · rw [leftTruncDeriv_ofArrow_mul_self]; exact μ.injective <| by
        rw [map_mul, AlgEquiv.apply_symm_apply, ← rightTruncDeriv_mul_of_mem_grade_succ k b _ hω.1,
          hω.map_vertexIdempotent_mul_eq (Nat.succ_le_succ (Nat.zero_le n)) s,
          rightTruncDeriv_mul_vertexIdempotent_self]
    · exact fun c _ hc ↦ leftTruncDeriv_ofArrow_mul_of_ne k b c.2.2 hc _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hexp : μ.symm ω =
      ∑ a : TotalArrow Q, μ.symm (ofArrow a.2.2) * μ.symm (leftTruncDeriv k a.2.2 ω) := by
    conv_lhs => rw [← sum_ofArrow_mul_leftTruncDeriv k hω.1]
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_mul _ _ _
  have hstep2 := congrArg μ hstep1.symm
  rw [AlgEquiv.apply_symm_apply, map_smul, map_smul, hexp, map_sum, map_sum] at hstep2
  rw [hstep2]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [leftTruncDeriv_mul_of_mem_grade_succ k b (hμ' a), map_mul, AlgEquiv.apply_symm_apply]

/-- **Coincidence of left and right derivation-quotient ideals** for a `μ`-twisted superpotential
of degree `e ≥ 1` with graded `μ`. -/
theorem derivationQuotientIdeal_eq_rightDerivationQuotientIdeal
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hμ : IsGradedPathAlgAut μ) {e : ℕ} (he : 1 ≤ e) {ω : pathAlgebra k Q}
    (hω : IsTwistedSuperpotential μ e ω) :
    derivationQuotientIdeal k Q ω = rightDerivationQuotientIdeal k Q ω := by
  let _ := Fintype.ofFinite Q; let _ (i j : Q) := Fintype.ofFinite (i ⟶ j)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp he)
  refine le_antisymm ?_ ?_
  · rw [derivationQuotientIdeal_def, TwoSidedIdeal.span_le]; rintro _ ⟨a, rfl⟩
    change leftTruncDeriv k a.2.2 ω ∈ rightDerivationQuotientIdeal k Q ω
    rw [leftTruncDeriv_eq_sum_rightTruncDeriv_of_isTwistedSuperpotential
      (fun b ↦ hμ 1 _ (ofArrow_mem_grade_one b.2.2)) hω a.2.2, ← TwoSidedIdeal.mem_asIdeal]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.sum_mem _ fun b _ ↦
      TwoSidedIdeal.mul_mem_left _ _ _
        (rightTruncDeriv_mem_rightDerivationQuotientIdeal k Q ω b.2.2))
  · rw [rightDerivationQuotientIdeal_def, TwoSidedIdeal.span_le]; rintro _ ⟨b, rfl⟩
    change rightTruncDeriv k b.2.2 ω ∈ derivationQuotientIdeal k Q ω
    rw [rightTruncDeriv_eq_sum_leftTruncDeriv_of_isTwistedSuperpotential
      (fun a ↦ hμ.symm 1 _ (ofArrow_mem_grade_one a.2.2)) hω b.2.2, ← TwoSidedIdeal.mem_asIdeal]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.sum_mem _ fun a _ ↦
      TwoSidedIdeal.mul_mem_left _ _ _
        (leftTruncDeriv_mem_derivationQuotientIdeal k Q ω a.2.2))
end DerivationQuotient

/-! ### Canonical vertex relation matrices and standardness -/
section CanonicalMatrices
section MatrixDefs
variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q]

/-- **Canonical left-right vertex relation matrix** `M_v^{\mathrm{can}}`: `(z, x)` entry is
`∂^R_x (∂^L_z ω)`. -/
noncomputable def superpotentialMatrixM (ω : pathAlgebra k Q) (σ : Q ≃ Q) (v : Q) :
    Matrix (InArrow Q (σ v)) (OutArrow Q v) (pathAlgebra k Q) :=
  Matrix.of fun z x ↦ rightTruncDeriv k x.2 (leftTruncDeriv k z.2 ω)

/-- **Canonical left-left vertex relation matrix** `N_v^{\mathrm{can}}`: `(z, w)` entry is
`∂^L_z (∂^L_w ω)`. -/
noncomputable def superpotentialMatrixN (ω : pathAlgebra k Q) (v : Q) :
    Matrix (InArrow Q v) (OutArrow Q v) (pathAlgebra k Q) :=
  Matrix.of fun z w ↦ leftTruncDeriv k z.2 (leftTruncDeriv k w.2 ω)

@[simp, grind =] theorem superpotentialMatrixM_apply (ω : pathAlgebra k Q) (σ : Q ≃ Q) (v : Q)
    (z : InArrow Q (σ v)) (x : OutArrow Q v) :
    superpotentialMatrixM k Q ω σ v z x = rightTruncDeriv k x.2 (leftTruncDeriv k z.2 ω) := by rfl

@[simp, grind =] theorem superpotentialMatrixN_apply (ω : pathAlgebra k Q) (v : Q)
    (z : InArrow Q v) (w : OutArrow Q v) :
    superpotentialMatrixN k Q ω v z w = leftTruncDeriv k z.2 (leftTruncDeriv k w.2 ω) := by rfl

theorem superpotentialMatrixM_mem_grade_one {ω : pathAlgebra k Q} (hω : ω ∈ grade k Q 3)
    (σ : Q ≃ Q) (v : Q) (z : InArrow Q (σ v)) (x : OutArrow Q v) :
    superpotentialMatrixM k Q ω σ v z x ∈ grade k Q 1 :=
  rightTruncDeriv_mem_grade k x.2 (leftTruncDeriv_mem_grade k z.2 hω)

theorem superpotentialMatrixN_mem_grade_one {ω : pathAlgebra k Q} (hω : ω ∈ grade k Q 3)
    (v : Q) (z : InArrow Q v) (w : OutArrow Q v) :
    superpotentialMatrixN k Q ω v z w ∈ grade k Q 1 :=
  leftTruncDeriv_mem_grade k z.2 (leftTruncDeriv_mem_grade k w.2 hω)

/-- **Bilinear factorization of `ω * e_v` via `M_v^{\mathrm{can}}`**. -/
theorem sum_superpotentialMatrixM_mul [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {ω : pathAlgebra k Q} (hω : ω ∈ grade k Q 3) (σ : Q ≃ Q) (v : Q)
    (hcorner : vertexIdempotent k (σ v) * ω * vertexIdempotent k v = ω * vertexIdempotent k v) :
    ∑ z : InArrow Q (σ v), ∑ x : OutArrow Q v,
        ofArrow z.2 * superpotentialMatrixM k Q ω σ v z x * ofArrow x.2 =
      ω * vertexIdempotent k v := by
  have hrow (z : InArrow Q (σ v)) :
      ∑ x : OutArrow Q v, ofArrow z.2 * superpotentialMatrixM k Q ω σ v z x * ofArrow x.2 =
        ofArrow z.2 * leftTruncDeriv k z.2 ω * vertexIdempotent k v := by
    simp only [superpotentialMatrixM_apply, mul_assoc, ← Finset.mul_sum]
    rw [sum_rightTruncDeriv_mul_outArrow k (leftTruncDeriv_mem_grade k z.2 hω) v]
  simp only [hrow, ← Finset.sum_mul, sum_inArrow_mul_leftTruncDeriv k hω (σ v), hcorner]

/-- The columns of `N_v^{\mathrm{can}}` recover `∂^L_w ω`. -/
theorem sum_inArrow_mul_superpotentialMatrixN [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {ω : pathAlgebra k Q} (hω : ω ∈ grade k Q 3) (v : Q) (w : OutArrow Q v) :
    ∑ z : InArrow Q v, ofArrow z.2 * superpotentialMatrixN k Q ω v z w =
      leftTruncDeriv k w.2 ω := by
  simp only [superpotentialMatrixN_apply]
  rw [sum_inArrow_mul_leftTruncDeriv k (leftTruncDeriv_mem_grade k w.2 hω) v,
    vertexIdempotent_mul_leftTruncDeriv]
end MatrixDefs

section Standardness
/-- **Standard matrix pair**: `M` and `N` over a `k`-algebra `A` form a standard pair if there
exist two-sided invertible scalar matrices `Q'` and `Q` over `k` with `M = Q' * N * Q`. -/
def IsStandardMatrixPair {k : Type w} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    (M : Matrix m n A) (N : Matrix m' n' A) : Prop :=
  ∃ (Q' : Matrix m m' k) (Q'inv : Matrix m' m k) (Q : Matrix n' n k) (Qinv : Matrix n n' k),
    Q' * Q'inv = 1 ∧ Q'inv * Q' = 1 ∧ Q * Qinv = 1 ∧ Qinv * Q = 1 ∧
      M = Q'.map (algebraMap k A) * N * Q.map (algebraMap k A)

theorem isStandardMatrixPair_def {k : Type w} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
    {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    [DecidableEq m] [DecidableEq m'] [DecidableEq n] [DecidableEq n']
    (M : Matrix m n A) (N : Matrix m' n' A) : IsStandardMatrixPair (k := k) M N ↔
      ∃ (Q' : Matrix m m' k) (Q'inv : Matrix m' m k) (Q : Matrix n' n k) (Qinv : Matrix n n' k),
        Q' * Q'inv = 1 ∧ Q'inv * Q' = 1 ∧ Q * Qinv = 1 ∧ Qinv * Q = 1 ∧
          M = Q'.map (algebraMap k A) * N * Q.map (algebraMap k A) := Iff.rfl

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q] [Finite Q]
/-- Scalar matrix of `μ` on outgoing arrows at `v`. -/
noncomputable def outArrowMatrix (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (σ : Q ≃ Q) (v : Q) :
    Matrix (OutArrow Q v) (OutArrow Q (σ v)) k :=
  Matrix.of fun b a ↦ (pathAlgebraBasis k Q).repr (μ (ofArrow b.2)) ⟨σ v, a.1, a.2.toPath⟩

/-- Scalar matrix of `μ.symm` on outgoing arrows at `σ v`. -/
noncomputable def outArrowInvMatrix (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q) (σ : Q ≃ Q)
    (v : Q) : Matrix (OutArrow Q (σ v)) (OutArrow Q v) k :=
  Matrix.of fun a b ↦ (pathAlgebraBasis k Q).repr (μ.symm (ofArrow a.2)) ⟨v, b.1, b.2.toPath⟩

@[simp, grind =] theorem outArrowMatrix_apply (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q)
    (σ : Q ≃ Q) (v : Q) (b : OutArrow Q v) (a : OutArrow Q (σ v)) :
    outArrowMatrix k Q μ σ v b a =
      (pathAlgebraBasis k Q).repr (μ (ofArrow b.2)) ⟨σ v, a.1, a.2.toPath⟩ := by rfl

@[simp, grind =] theorem outArrowInvMatrix_apply (μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q)
    (σ : Q ≃ Q) (v : Q) (a : OutArrow Q (σ v)) (b : OutArrow Q v) :
    outArrowInvMatrix k Q μ σ v a b =
      (pathAlgebraBasis k Q).repr (μ.symm (ofArrow a.2)) ⟨v, b.1, b.2.toPath⟩ := by rfl
end Standardness

section Intertwiner
variable {k : Type w} {Q : Type u} [CommRing k] [Quiver.{v} Q]

private lemma leftTruncDeriv_eq_repr_smul_vertexIdempotent {y : pathAlgebra k Q}
    (hy : y ∈ grade k Q 1) {s t : Q} (a : s ⟶ t) :
    leftTruncDeriv k a y =
      (pathAlgebraBasis k Q).repr y ⟨s, t, a.toPath⟩ • vertexIdempotent k s := by
  classical
  exact grade_lin_eq (by simp)
    (fun _ _ h1 h2 ↦ by simp only [map_add, Finsupp.add_apply, add_smul, h1, h2])
    (fun _ _ h1 ↦ by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, h1])
    (fun {u v} p hp ↦ by
      cases p with
      | nil => simp at hp
      | @cons m _ p' b =>
        have hp0 : p'.length = 0 := by rw [_root_.Quiver.Path.length_cons] at hp; omega
        obtain rfl := p'.eq_of_length_zero hp0; obtain rfl := p'.eq_nil_of_length_zero hp0
        rw [ofPath_eq_single, pathAlgebraBasis_repr_single, ← ofPath_eq_single,
          leftTruncDeriv_ofPath_cons]
        by_cases h1 : (⟨u, v, b⟩ : TotalArrow Q) = ⟨s, t, a⟩
        · obtain ⟨rfl, rfl, h⟩ := totalArrow_inj h1; obtain rfl := eq_of_heq h
          rw [ite_eq_left rfl, show _root_.Quiver.Path.nil.cons b = b.toPath from rfl,
            Finsupp.single_eq_same, one_smul, vertexIdempotent_eq_ofPath]
        · rw [ite_eq_right h1, show _root_.Quiver.Path.nil.cons b = b.toPath from rfl,
            Finsupp.single_eq_of_ne (Ne.symm ((totalPath_toPath_eq_iff b a).not.mpr h1)),
            zero_smul]) hy

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
private lemma eq_sum_repr_ofArrow_of_mem_grade_one {y : pathAlgebra k Q} (hy : y ∈ grade k Q 1) :
    y = ∑ a : TotalArrow Q,
      (pathAlgebraBasis k Q).repr y ⟨a.1, a.2.1, a.2.2.toPath⟩ • ofArrow a.2.2 := by
  conv_lhs => rw [← sum_ofArrow_mul_leftTruncDeriv k hy]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [leftTruncDeriv_eq_repr_smul_vertexIdempotent hy a.2.2, mul_smul_comm,
    ofArrow_mul_vertexIdempotent_self]

private lemma map_ofArrow_eq_sum_outArrow_aux {ν : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    (hν1 : ∀ {s t : Q} (e : s ⟶ t), ν (ofArrow e) ∈ grade k Q 1) {v w : Q}
    (hvw : ν (vertexIdempotent k v) = vertexIdempotent k w) (b : OutArrow Q v) :
    ν (ofArrow b.2) = ∑ a : OutArrow Q w,
      (pathAlgebraBasis k Q).repr (ν (ofArrow b.2)) ⟨w, a.1, a.2.toPath⟩ • ofArrow a.2 := by
  classical
  have hcorner : ν (ofArrow b.2) * vertexIdempotent k w = ν (ofArrow b.2) := by
    rw [← hvw, ← map_mul, ofArrow_mul_vertexIdempotent_self]
  conv_lhs => rw [← hcorner, eq_sum_repr_ofArrow_of_mem_grade_one (hν1 b.2)]
  rw [Finset.sum_mul, Fintype.sum_sigma, Finset.sum_eq_single w]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only; rw [smul_mul_assoc, ofArrow_mul_vertexIdempotent_self]
  · intro u _ hu; refine Finset.sum_eq_zero fun a _ ↦ ?_
    dsimp only
    rw [smul_mul_assoc, ofArrow_eq_ofPath a.2, ofPath_mul_vertexIdempotent_of_ne _ hu.symm,
      smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma outArrow_basis_sum {u : Q} (f : OutArrow Q u → k) (b : OutArrow Q u) :
    ∑ x : OutArrow Q u, f x * (pathAlgebraBasis k Q).repr (ofArrow x.2) ⟨u, b.1, b.2.toPath⟩ =
      f b := by
  classical
  rw [Finset.sum_eq_single b]
  · rw [ofArrow_eq_ofPath, ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.single_eq_same,
      mul_one]
  · intro x _ hx; rw [ofArrow_eq_ofPath, ofPath_eq_single, pathAlgebraBasis_repr_single,
      Finsupp.single_eq_of_ne (Ne.symm ((outArrow_toPath_eq_iff x b).not.mpr hx)), mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

private lemma outArrow_mat_mul_eq_one {u w : Q} [DecidableEq (OutArrow Q u)]
    {ν₁ ν₂ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} (hinv : ∀ x, ν₂ (ν₁ x) = x)
    (h1 : ∀ {s t : Q} (e : s ⟶ t), ν₁ (ofArrow e) ∈ grade k Q 1)
    (h2 : ∀ {s t : Q} (e : s ⟶ t), ν₂ (ofArrow e) ∈ grade k Q 1)
    (hv1 : ν₁ (vertexIdempotent k u) = vertexIdempotent k w)
    (hv2 : ν₂ (vertexIdempotent k w) = vertexIdempotent k u) :
    Matrix.of (fun (b : OutArrow Q u) (a : OutArrow Q w) ↦
        (pathAlgebraBasis k Q).repr (ν₁ (ofArrow b.2)) ⟨w, a.1, a.2.toPath⟩) *
      Matrix.of (fun (a : OutArrow Q w) (b : OutArrow Q u) ↦
        (pathAlgebraBasis k Q).repr (ν₂ (ofArrow a.2)) ⟨u, b.1, b.2.toPath⟩) = 1 := by
  classical
  ext b₁ b₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have h := congrArg (fun z : pathAlgebra k Q ↦
      (pathAlgebraBasis k Q).repr z ⟨u, b₂.1, b₂.2.toPath⟩)
    ((hinv (ofArrow b₁.2)).symm.trans (congrArg ν₂ (map_ofArrow_eq_sum_outArrow_aux h1 hv1 b₁)))
  rw [map_sum, Finset.sum_congr rfl fun a _ ↦ by
      rw [map_smul, map_ofArrow_eq_sum_outArrow_aux h2 hv2 a]] at h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, outArrow_basis_sum] at h
  conv_lhs at h => rw [ofArrow_eq_ofPath, ofPath_eq_single, pathAlgebraBasis_repr_single]
  dsimp only [Matrix.of_apply]; rw [← h]
  by_cases h12 : b₁ = b₂
  · subst h12; rw [Finsupp.single_eq_same, ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne (Ne.symm ((outArrow_toPath_eq_iff b₁ b₂).not.mpr h12)),
      ite_eq_right h12]

/-- `outArrowMatrix` and `outArrowInvMatrix` are right-inverse: `P_v * Q_v = 1`. -/
theorem outArrowMatrix_mul_outArrowInvMatrix {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    {σ : Q ≃ Q} (hμ : IsVertexPermutingAut μ σ) (v : Q) [DecidableEq (OutArrow Q v)] :
    outArrowMatrix k Q μ σ v * outArrowInvMatrix k Q μ σ v = 1 :=
  outArrow_mat_mul_eq_one μ.symm_apply_apply
    (fun e ↦ hμ.1 1 _ (ofArrow_mem_grade_one e)) (fun e ↦ hμ.1.symm 1 _ (ofArrow_mem_grade_one e))
    (hμ.2 v) (by rw [hμ.symm.2 (σ v), Equiv.symm_apply_apply])

/-- `outArrowInvMatrix` and `outArrowMatrix` are left-inverse: `Q_v * P_v = 1`. -/
theorem outArrowInvMatrix_mul_outArrowMatrix {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q}
    {σ : Q ≃ Q} (hμ : IsVertexPermutingAut μ σ) (v : Q) [DecidableEq (OutArrow Q (σ v))] :
    outArrowInvMatrix k Q μ σ v * outArrowMatrix k Q μ σ v = 1 :=
  outArrow_mat_mul_eq_one μ.apply_symm_apply
    (fun e ↦ hμ.1.symm 1 _ (ofArrow_mem_grade_one e)) (fun e ↦ hμ.1 1 _ (ofArrow_mem_grade_one e))
    (by rw [hμ.symm.2 (σ v), Equiv.symm_apply_apply]) (hμ.2 v)

/-- **Canonical intertwiner identity** `M_v^{\mathrm{can}} = N_{σ v}^{\mathrm{can}} * Q_v`. -/
theorem superpotentialMatrixM_eq_superpotentialMatrixN_mul
    {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} {σ : Q ≃ Q} (hμ : IsVertexPermutingAut μ σ)
    {ω : pathAlgebra k Q} (hω : IsTwistedSuperpotential μ 3 ω) (v : Q) :
    superpotentialMatrixM k Q ω σ v =
      superpotentialMatrixN k Q ω (σ v) *
        (outArrowInvMatrix k Q μ σ v).map (algebraMap k (pathAlgebra k Q)) := by
  classical
  ext z b
  rw [superpotentialMatrixM_apply, Matrix.mul_apply, leftTruncDeriv_rightTruncDeriv_comm,
    rightTruncDeriv_eq_sum_leftTruncDeriv_of_isTwistedSuperpotential (n := 2)
      (fun a ↦ hμ.1.symm 1 _ (ofArrow_mem_grade_one a.2.2)) hω b.2]
  simp only [neg_one_sq, one_smul, map_sum, Matrix.map_apply, superpotentialMatrixN_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (σ v)]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    rw [leftTruncDeriv_eq_repr_smul_vertexIdempotent (hμ.1.symm 1 _ (ofArrow_mem_grade_one a.2)),
      map_smul, hμ.2 v, smul_mul_assoc, vertexIdempotent_mul_leftTruncDeriv, map_smul,
      ← outArrowInvMatrix_apply k Q μ σ v a b, Algebra.smul_def, Algebra.commutes]
  · intro u _ hu; refine Finset.sum_eq_zero fun a _ ↦ ?_; dsimp only
    rw [leftTruncDeriv_eq_repr_smul_vertexIdempotent (hμ.1.symm 1 _ (ofArrow_mem_grade_one a.2))]
    have hmul : μ.symm (ofArrow a.2) * vertexIdempotent k v = 0 := by
      have h2 := congrArg μ.symm (show ofArrow a.2 * vertexIdempotent k (σ v) = 0 by
        rw [ofArrow_eq_ofPath, ofPath_mul_vertexIdempotent_of_ne _ hu.symm])
      rwa [map_mul, map_zero, hμ.symm.2 (σ v), Equiv.symm_apply_apply] at h2
    have hzero : (pathAlgebraBasis k Q).repr (μ.symm (ofArrow a.2)) ⟨v, b.1, b.2.toPath⟩ = 0 := by
      simpa only [pathAlgebraBasis_repr_mul_vertexIdempotent, ite_true, map_zero,
        Finsupp.zero_apply] using congrArg (fun w : pathAlgebra k Q ↦
          (pathAlgebraBasis k Q).repr w ⟨v, b.1, b.2.toPath⟩) hmul
    rw [hzero, zero_smul, map_zero, zero_mul, map_zero]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- **Bilinear factorization of `e_u * ω` via `N_u^{\mathrm{can}}`**. -/
theorem sum_superpotentialMatrixN_mul_symm {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} {σ : Q ≃ Q}
    (hμ : IsVertexPermutingAut μ σ) {ω : pathAlgebra k Q} (hω : IsTwistedSuperpotential μ 3 ω)
    (u : Q) :
    ∑ z : InArrow Q u, ∑ a : OutArrow Q u,
        ofArrow z.2 * superpotentialMatrixN k Q ω u z a * μ.symm (ofArrow a.2) =
      vertexIdempotent k u * ω := by
  obtain ⟨v, rfl⟩ : ∃ v, σ v = u := ⟨σ.symm u, Equiv.apply_symm_apply σ u⟩
  have hsymm (a : OutArrow Q (σ v)) : μ.symm (ofArrow a.2) =
      ∑ b : OutArrow Q v, outArrowInvMatrix k Q μ σ v a b • ofArrow b.2 :=
    map_ofArrow_eq_sum_outArrow_aux (fun e ↦ hμ.1.symm 1 _ (ofArrow_mem_grade_one e))
      (by rw [hμ.symm.2 (σ v), Equiv.symm_apply_apply]) a
  calc
    ∑ z : InArrow Q (σ v), ∑ a : OutArrow Q (σ v),
        ofArrow z.2 * superpotentialMatrixN k Q ω (σ v) z a * μ.symm (ofArrow a.2)
      = ∑ z : InArrow Q (σ v), ∑ b : OutArrow Q v,
          ofArrow z.2 * superpotentialMatrixM k Q ω σ v z b * ofArrow b.2 := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [hsymm, Finset.mul_sum, mul_smul_comm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hM :=
          congrFun (congrFun (superpotentialMatrixM_eq_superpotentialMatrixN_mul hμ hω v) z) b
        rw [Matrix.mul_apply] at hM; rw [hM, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm,
            smul_mul_assoc]
    _ = ω * vertexIdempotent k v :=
        sum_superpotentialMatrixM_mul k Q hω.1 σ v (hω.vertexIdempotent_mul_mul_eq hμ (by decide) v)
    _ = vertexIdempotent k (σ v) * ω := by
        rw [← hμ.2 v, hω.map_vertexIdempotent_mul_eq (by decide) v]

/-- **Standardness of canonical superpotential matrix pairs**. -/
theorem isStandardMatrixPair_superpotentialMatrixM_superpotentialMatrixN
    {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} {σ : Q ≃ Q} (hμ : IsVertexPermutingAut μ σ)
    {ω : pathAlgebra k Q} (hω : IsTwistedSuperpotential μ 3 ω) (v : Q)
    [DecidableEq (InArrow Q (σ v))] [DecidableEq (OutArrow Q v)] [DecidableEq (OutArrow Q (σ v))] :
    IsStandardMatrixPair (k := k)
      (superpotentialMatrixM k Q ω σ v) (superpotentialMatrixN k Q ω (σ v)) :=
  ⟨1, 1, outArrowInvMatrix k Q μ σ v, outArrowMatrix k Q μ σ v, mul_one 1, mul_one 1,
    outArrowInvMatrix_mul_outArrowMatrix hμ v, outArrowMatrix_mul_outArrowInvMatrix hμ v, by
      rw [Matrix.map_one (algebraMap k (pathAlgebra k Q)) (map_zero _) (map_one _), Matrix.one_mul]
      exact superpotentialMatrixM_eq_superpotentialMatrixN_mul hμ hω v⟩
end Intertwiner

section ReindexedIntertwiner
variable {k : Type w} {Q : Type u} [CommRing k] [Quiver.{v} Q] [Finite Q]
  [∀ i j : Q, Finite (i ⟶ j)]

/-- **Reindexed intertwiner identity for a vertex-fixing graded automorphism.** Given equivalences
`ein : I ≃ InArrow Q v` and `eout : J ≃ OutArrow Q v`, a vertex-fixing `μ` produces two-sided
invertible scalar matrices `Q_mat, Q_inv : Matrix J J k` intertwining the reindexed canonical
relation matrices over `DerivationQuotient k Q ω`. -/
theorem exists_invertible_submatrix_of_isTwistedSuperpotential_refl
    {I J : Type*} [Fintype J] [DecidableEq J]
    {μ : pathAlgebra k Q ≃ₐ[k] pathAlgebra k Q} (hμ : IsVertexPermutingAut μ (Equiv.refl Q))
    {ω : pathAlgebra k Q} (hω : IsTwistedSuperpotential μ 3 ω) (v : Q)
    (ein : I ≃ InArrow Q v) (eout : J ≃ OutArrow Q v) :
    ∃ Q_mat Q_inv : Matrix J J k,
      Q_mat * Q_inv = 1 ∧ Q_inv * Q_mat = 1 ∧
      Matrix.of (fun i j ↦ mkDerivationQuotientAlgHom k Q ω
          (superpotentialMatrixM k Q ω (Equiv.refl Q) v (ein i) (eout j))) =
        Matrix.of (fun i j ↦ mkDerivationQuotientAlgHom k Q ω
            (superpotentialMatrixN k Q ω v (ein i) (eout j))) *
          Q_mat.map (algebraMap k (DerivationQuotient k Q ω)) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ (i j : Q) := Fintype.ofFinite (i ⟶ j)
  let Ainv : Matrix (OutArrow Q v) (OutArrow Q v) k := outArrowInvMatrix k Q μ (Equiv.refl Q) v
  let A : Matrix (OutArrow Q v) (OutArrow Q v) k := outArrowMatrix k Q μ (Equiv.refl Q) v
  have hAAinv : Ainv * A = 1 := outArrowInvMatrix_mul_outArrowMatrix hμ v
  have hAinvA : A * Ainv = 1 := outArrowMatrix_mul_outArrowInvMatrix hμ v
  let Q_mat : Matrix J J k := Ainv.submatrix eout eout
  let Q_inv : Matrix J J k := A.submatrix eout eout
  have h1 : Q_mat * Q_inv = 1 := by
    dsimp only [Q_mat, Q_inv]
    rw [Matrix.submatrix_mul_equiv, hAAinv, Matrix.submatrix_one_equiv]
  have h2 : Q_inv * Q_mat = 1 := by
    dsimp only [Q_mat, Q_inv]
    rw [Matrix.submatrix_mul_equiv, hAinvA, Matrix.submatrix_one_equiv]
  refine ⟨Q_mat, Q_inv, h1, h2, Matrix.ext fun i j ↦ ?_⟩
  have hMeq : (superpotentialMatrixM k Q ω (Equiv.refl Q) v :
        Matrix (InArrow Q v) (OutArrow Q v) (pathAlgebra k Q)) =
      superpotentialMatrixN k Q ω v * Ainv.map (algebraMap k (pathAlgebra k Q)) :=
    superpotentialMatrixM_eq_superpotentialMatrixN_mul hμ hω v
  have hM := congrFun (congrFun hMeq (ein i)) (eout j)
  rw [Matrix.mul_apply, ← eout.sum_comp] at hM
  have hMij := congrArg (mkDerivationQuotientAlgHom k Q ω) hM
  rw [Matrix.of_apply, show superpotentialMatrixM k Q ω (Equiv.refl Q) v (ein i) (eout j) =
      (superpotentialMatrixM k Q ω (Equiv.refl Q) v :
        Matrix (InArrow Q v) (OutArrow Q v) (pathAlgebra k Q)) (ein i) (eout j) from rfl,
    hMij, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.of_apply, Q_mat, Matrix.submatrix_apply, Matrix.map_apply]
  rw [map_mul]
  rfl
end ReindexedIntertwiner
end CanonicalMatrices

/-! ### Concrete witnesses: 3D quantum polynomial ring and non-superpotential cubic -/
section Witnesses
/-- Arrow equality on `ThreeLoopQuiver` is decidable (inherited from `Fin 3`). -/
instance instDecidableEqHomThreeLoopQuiver (u v : ThreeLoopQuiver) : DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (Fin 3))

variable (k : Type w) [CommRing k]
/-- The 3D quantum polynomial ring twisted superpotential
`ω = x(yz - rzy) + py(qzx - xz) + qrz(xy - pyx)` on `ThreeLoopQuiver`. -/
noncomputable def quantumThreeSpaceSuperpotential (p q r : kˣ) : pathAlgebra k ThreeLoopQuiver :=
  let x : pathAlgebra k ThreeLoopQuiver := ofArrow (ThreeLoopQuiver.arrow 0)
  let y : pathAlgebra k ThreeLoopQuiver := ofArrow (ThreeLoopQuiver.arrow 1)
  let z : pathAlgebra k ThreeLoopQuiver := ofArrow (ThreeLoopQuiver.arrow 2)
  x * (y * z - (r : k) • (z * y)) + (p : k) • (y * ((q : k) • (z * x) - x * z)) +
    ((q : k) * (r : k)) • (z * (x * y - (p : k) • (y * x)))

theorem quantumThreeSpaceSuperpotential_def (p q r : kˣ) :
    quantumThreeSpaceSuperpotential k p q r =
      ofArrow (ThreeLoopQuiver.arrow 0) *
          (ofArrow (ThreeLoopQuiver.arrow 1) * ofArrow (ThreeLoopQuiver.arrow 2) -
            (r : k) • (ofArrow (ThreeLoopQuiver.arrow 2) * ofArrow (ThreeLoopQuiver.arrow 1))) +
        (p : k) • (ofArrow (ThreeLoopQuiver.arrow 1) *
          ((q : k) • (ofArrow (ThreeLoopQuiver.arrow 2) * ofArrow (ThreeLoopQuiver.arrow 0)) -
            ofArrow (ThreeLoopQuiver.arrow 0) * ofArrow (ThreeLoopQuiver.arrow 2))) +
        ((q : k) * (r : k)) • (ofArrow (ThreeLoopQuiver.arrow 2) *
          (ofArrow (ThreeLoopQuiver.arrow 0) * ofArrow (ThreeLoopQuiver.arrow 1) -
            (p : k) • (ofArrow (ThreeLoopQuiver.arrow 1) * ofArrow (ThreeLoopQuiver.arrow 0)))) :=
  by rfl

/-- Unit arrow weights for `T_{p, q, r}`: `x ↦ (pq)⁻¹ x`, `y ↦ (p/r) y`, `z ↦ (qr) z`. -/
def quantumThreeSpaceWeights (p q r : kˣ) ⦃a b : ThreeLoopQuiver⦄ (e : a ⟶ b) : kˣ :=
  (fun i : Fin 3 ↦ match i with | 0 => (p * q)⁻¹ | 1 => p * r⁻¹ | 2 => q * r) e

/-- Diagonal intertwiner entries `(pq, r/p, (qr)⁻¹)` for `T_{p, q, r}`. -/
def quantumThreeSpaceDiag (p q r : kˣ) (a : OutArrow ThreeLoopQuiver .vertex) : k :=
  (fun i : Fin 3 ↦ match i with
    | 0 => ((p * q : kˣ) : k) | 1 => ((r * p⁻¹ : kˣ) : k) | 2 => (((q * r)⁻¹ : kˣ) : k)) a.2

/-- Nakayama automorphism `μ` of `T_{p, q, r}` lifted to `pathAlgebra k ThreeLoopQuiver`. -/
noncomputable def quantumThreeSpaceAut (p q r : kˣ) :
    pathAlgebra k ThreeLoopQuiver ≃ₐ[k] pathAlgebra k ThreeLoopQuiver :=
  rescaleAlgEquiv (quantumThreeSpaceWeights k p q r)

theorem isVertexPermutingAut_quantumThreeSpaceAut (p q r : kˣ) :
    IsVertexPermutingAut (quantumThreeSpaceAut k p q r) (Equiv.refl ThreeLoopQuiver) :=
  isVertexPermutingAut_rescaleAlgEquiv (quantumThreeSpaceWeights k p q r)

private lemma threeLoop_triple_mem (i j l : Fin 3) :
    (ofArrow (ThreeLoopQuiver.arrow i) * ofArrow (ThreeLoopQuiver.arrow j) *
      ofArrow (ThreeLoopQuiver.arrow l) : pathAlgebra k ThreeLoopQuiver) ∈
      grade k ThreeLoopQuiver 3 :=
  grade_mul_grade_le 2 1 (Submodule.mul_mem_mul (grade_mul_grade_le 1 1 (Submodule.mul_mem_mul
    (ofArrow_mem_grade_one _) (ofArrow_mem_grade_one _))) (ofArrow_mem_grade_one _))

private lemma threeLoop_cyclicShift_triple (μ : pathAlgebra k ThreeLoopQuiver ≃ₐ[k] _)
    (i j l : Fin 3) :
    cyclicShift k ThreeLoopQuiver μ 3
      (ofArrow (ThreeLoopQuiver.arrow i) * ofArrow (ThreeLoopQuiver.arrow j) *
        ofArrow (ThreeLoopQuiver.arrow l)) =
      μ (ofArrow (ThreeLoopQuiver.arrow l)) *
        (ofArrow (ThreeLoopQuiver.arrow i) * ofArrow (ThreeLoopQuiver.arrow j)) := by
  have h2 : (ofArrow (ThreeLoopQuiver.arrow i) * ofArrow (ThreeLoopQuiver.arrow j) :
      pathAlgebra k ThreeLoopQuiver) ∈ grade k ThreeLoopQuiver 2 :=
    grade_mul_grade_le 1 1 (Submodule.mul_mem_mul
      (ofArrow_mem_grade_one _) (ofArrow_mem_grade_one _))
  rw [cyclicShift_mul_ofArrow_of_mem_grade μ h2 (ThreeLoopQuiver.arrow l), mul_assoc,
    ofArrow_mul_vertexIdempotent_self]

private lemma threeLoop_arrow_total_ne {i d : Fin 3} (h : i ≠ d) :
    (⟨.vertex, .vertex, ThreeLoopQuiver.arrow i⟩ : TotalArrow ThreeLoopQuiver) ≠
      ⟨.vertex, .vertex, ThreeLoopQuiver.arrow d⟩ := fun heq ↦
  h (ThreeLoopQuiver.arrow_injective (eq_of_heq (totalArrow_inj heq).2.2))

private lemma threeLoop_leftDeriv3 (d i j l : Fin 3) :
    leftTruncDeriv k (ThreeLoopQuiver.arrow d)
      (ofArrow (ThreeLoopQuiver.arrow i) * ofArrow (ThreeLoopQuiver.arrow j) *
        ofArrow (ThreeLoopQuiver.arrow l)) =
      if i = d then ofArrow (ThreeLoopQuiver.arrow j) * ofArrow (ThreeLoopQuiver.arrow l)
      else 0 := by
  rw [mul_assoc]; by_cases h : i = d
  · subst h; rw [ite_eq_left rfl, leftTruncDeriv_ofArrow_mul_self, ← mul_assoc,
      vertexIdempotent_mul_ofArrow_self]
  · rw [ite_eq_right h, leftTruncDeriv_ofArrow_mul_of_ne k _ _ (threeLoop_arrow_total_ne h)]

private lemma threeLoop_rightDeriv2 (d j l : Fin 3) :
    rightTruncDeriv k (ThreeLoopQuiver.arrow d)
      (ofArrow (ThreeLoopQuiver.arrow j) * ofArrow (ThreeLoopQuiver.arrow l)) =
      if l = d then ofArrow (ThreeLoopQuiver.arrow j) else 0 := by
  by_cases h : l = d
  · subst h
    rw [ite_eq_left rfl, rightTruncDeriv_mul_ofArrow_self, ofArrow_mul_vertexIdempotent_self]
  · rw [ite_eq_right h, rightTruncDeriv_mul_ofArrow_of_ne k _ _ (threeLoop_arrow_total_ne h)]

private lemma threeLoop_leftDeriv2 (d j l : Fin 3) :
    leftTruncDeriv k (ThreeLoopQuiver.arrow d)
      (ofArrow (ThreeLoopQuiver.arrow j) * ofArrow (ThreeLoopQuiver.arrow l)) =
      if j = d then ofArrow (ThreeLoopQuiver.arrow l) else 0 := by
  by_cases h : j = d
  · subst h
    rw [ite_eq_left rfl, leftTruncDeriv_ofArrow_mul_self, vertexIdempotent_mul_ofArrow_self]
  · rw [ite_eq_right h, leftTruncDeriv_ofArrow_mul_of_ne k _ _ (threeLoop_arrow_total_ne h)]

private lemma quantumThreeSpaceSuperpotential_expand (p q r : kˣ) :
    quantumThreeSpaceSuperpotential k p q r =
      ofArrow (ThreeLoopQuiver.arrow 0) * ofArrow (ThreeLoopQuiver.arrow 1) *
          ofArrow (ThreeLoopQuiver.arrow 2) -
        (r : k) • (ofArrow (ThreeLoopQuiver.arrow 0) * ofArrow (ThreeLoopQuiver.arrow 2) *
          ofArrow (ThreeLoopQuiver.arrow 1)) +
        ((p : k) * (q : k)) • (ofArrow (ThreeLoopQuiver.arrow 1) *
          ofArrow (ThreeLoopQuiver.arrow 2) * ofArrow (ThreeLoopQuiver.arrow 0)) -
        (p : k) • (ofArrow (ThreeLoopQuiver.arrow 1) * ofArrow (ThreeLoopQuiver.arrow 0) *
          ofArrow (ThreeLoopQuiver.arrow 2)) +
        ((q : k) * (r : k)) • (ofArrow (ThreeLoopQuiver.arrow 2) *
          ofArrow (ThreeLoopQuiver.arrow 0) * ofArrow (ThreeLoopQuiver.arrow 1)) -
        ((p : k) * (q : k) * (r : k)) • (ofArrow (ThreeLoopQuiver.arrow 2) *
          ofArrow (ThreeLoopQuiver.arrow 1) * ofArrow (ThreeLoopQuiver.arrow 0)) := by
  rw [quantumThreeSpaceSuperpotential_def]
  simp only [mul_sub, smul_sub, mul_smul_comm, smul_smul, ← mul_assoc]
  rw [show (q : k) * (r : k) * (p : k) = (p : k) * (q : k) * (r : k) by ring]; abel

/-- **3D quantum polynomial ring twisted superpotential witness**. -/
theorem isTwistedSuperpotential_quantumThreeSpace (p q r : kˣ) :
    IsTwistedSuperpotential (quantumThreeSpaceAut k p q r) 3
      (quantumThreeSpaceSuperpotential k p q r) := by
  rw [isTwistedSuperpotential_def, quantumThreeSpaceSuperpotential_expand]
  refine ⟨Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (threeLoop_triple_mem k 0 1 2)
        (Submodule.smul_mem _ _ (threeLoop_triple_mem k 0 2 1)))
      (Submodule.smul_mem _ _ (threeLoop_triple_mem k 1 2 0)))
      (Submodule.smul_mem _ _ (threeLoop_triple_mem k 1 0 2)))
      (Submodule.smul_mem _ _ (threeLoop_triple_mem k 2 0 1)))
      (Submodule.smul_mem _ _ (threeLoop_triple_mem k 2 1 0)), ?_⟩
  simp only [map_sub, map_add, map_smul, threeLoop_cyclicShift_triple, quantumThreeSpaceAut,
    rescaleAlgEquiv_ofArrow, smul_mul_assoc, smul_smul, ← mul_assoc,
    show (-1 : k) ^ (3 - 1) = 1 by norm_num, one_smul]
  simp only [quantumThreeSpaceWeights, ThreeLoopQuiver.arrow_def]
  have h0 : (p : k) * (q : k) * (((p * q)⁻¹ : kˣ) : k) = 1 := by
    simpa only [Units.val_mul] using Units.mul_inv (p * q)
  have h1 : (r : k) * ((p * r⁻¹ : kˣ) : k) = (p : k) := by
    simp only [Units.val_mul]; rw [mul_left_comm, Units.mul_inv, mul_one]
  have h2 : (q : k) * (r : k) * ((p * r⁻¹ : kˣ) : k) = (p : k) * (q : k) := by
    simp only [Units.val_mul]; rw [mul_assoc, mul_left_comm (r : k), Units.mul_inv, mul_one,
      mul_comm]
  have h3 : (p : k) * (q : k) * (r : k) * (((p * q)⁻¹ : kˣ) : k) = (r : k) := by
    rw [mul_right_comm ((p : k) * (q : k)), h0, one_mul]
  have h4 : (p : k) * ((q * r : kˣ) : k) = (p : k) * (q : k) * (r : k) := by
    simp only [Units.val_mul, mul_assoc]
  rw [h0, one_smul, h1, h2, h3, h4, Units.val_mul q r]; abel

/-- Explicit diagonal intertwiner `Q = diag(pq, r/p, (qr)⁻¹)` for `T_{p, q, r}`. -/
theorem quantumThreeSpace_outArrowInvMatrix_eq_diagonal (p q r : kˣ) :
    outArrowInvMatrix k ThreeLoopQuiver (quantumThreeSpaceAut k p q r)
      (Equiv.refl ThreeLoopQuiver) .vertex =
    Matrix.diagonal (quantumThreeSpaceDiag k p q r) := by
  classical
  ext ⟨v₁, a₁⟩ ⟨v₂, a₂⟩; cases v₁; cases v₂
  rw [outArrowInvMatrix_apply, quantumThreeSpaceAut, rescaleAlgEquiv_symm_ofArrow, map_smul,
    ofArrow_eq_ofPath, ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.smul_apply,
    smul_eq_mul]
  dsimp only [Equiv.refl_apply]
  by_cases h2 : (⟨.vertex, a₁⟩ : OutArrow ThreeLoopQuiver .vertex) = ⟨.vertex, a₂⟩
  · obtain rfl : a₁ = a₂ := eq_of_heq (Sigma.mk.inj_iff.1 h2).2
    rw [Finsupp.single_eq_same, mul_one,
      Matrix.diagonal_apply_eq (quantumThreeSpaceDiag k p q r) ⟨.vertex, a₁⟩]
    change (((quantumThreeSpaceWeights k p q r a₁)⁻¹ : kˣ) : k) =
      quantumThreeSpaceDiag k p q r ⟨.vertex, a₁⟩
    unfold quantumThreeSpaceWeights quantumThreeSpaceDiag
    dsimp only; generalize (a₁ : Fin 3) = i; fin_cases i <;> simp [mul_comm]
  · rw [Finsupp.single_eq_of_ne (Ne.symm ((outArrow_toPath_eq_iff (⟨.vertex, a₁⟩ :
        OutArrow ThreeLoopQuiver .vertex) ⟨.vertex, a₂⟩).not.mpr h2)), mul_zero,
      Matrix.diagonal_apply_ne (quantumThreeSpaceDiag k p q r) h2]

/-- **Lamkin's 3D quantum polynomial ring canonical matrix identity**:
`M^{\mathrm{can}} = N^{\mathrm{can}} * diag(pq, r/p, (qr)⁻¹)`. -/
theorem quantumThreeSpace_superpotentialMatrixM_eq_mul_diagonal (p q r : kˣ) :
    superpotentialMatrixM k ThreeLoopQuiver (quantumThreeSpaceSuperpotential k p q r)
      (Equiv.refl ThreeLoopQuiver) .vertex =
    superpotentialMatrixN k ThreeLoopQuiver (quantumThreeSpaceSuperpotential k p q r) .vertex *
      (Matrix.diagonal (quantumThreeSpaceDiag k p q r)).map
        (algebraMap k (pathAlgebra k ThreeLoopQuiver)) := by
  rw [← quantumThreeSpace_outArrowInvMatrix_eq_diagonal k p q r]
  exact superpotentialMatrixM_eq_superpotentialMatrixN_mul
    (isVertexPermutingAut_quantumThreeSpaceAut k p q r)
    (isTwistedSuperpotential_quantumThreeSpace k p q r) .vertex

/-- Explicit `(i, j)` entries of `M^{\mathrm{can}}` for `T_{p, q, r}`. -/
theorem quantumThreeSpace_superpotentialMatrixM_entry (p q r : kˣ) (i j : Fin 3) :
    superpotentialMatrixM k ThreeLoopQuiver (quantumThreeSpaceSuperpotential k p q r)
      (Equiv.refl ThreeLoopQuiver) .vertex
      ⟨.vertex, ThreeLoopQuiver.arrow i⟩ ⟨.vertex, ThreeLoopQuiver.arrow j⟩ =
    match i, j with
    | 0, 1 => -(r : k) • ofArrow (ThreeLoopQuiver.arrow 2)
    | 0, 2 => ofArrow (ThreeLoopQuiver.arrow 1)
    | 1, 0 => ((p : k) * (q : k)) • ofArrow (ThreeLoopQuiver.arrow 2)
    | 1, 2 => -(p : k) • ofArrow (ThreeLoopQuiver.arrow 0)
    | 2, 0 => -((p : k) * (q : k) * (r : k)) • ofArrow (ThreeLoopQuiver.arrow 1)
    | 2, 1 => ((q : k) * (r : k)) • ofArrow (ThreeLoopQuiver.arrow 0)
    | _, _ => 0 := by
  rw [superpotentialMatrixM_apply, quantumThreeSpaceSuperpotential_expand]
  simp only [map_sub, map_add, map_smul, threeLoop_leftDeriv3]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false, smul_zero, sub_zero, zero_sub,
      add_zero, zero_add, map_zero, threeLoop_rightDeriv2, neg_smul]

/-- Explicit `(i, j)` entries of `N^{\mathrm{can}}` for `T_{p, q, r}`. -/
theorem quantumThreeSpace_superpotentialMatrixN_entry (p q r : kˣ) (i j : Fin 3) :
    superpotentialMatrixN k ThreeLoopQuiver (quantumThreeSpaceSuperpotential k p q r) .vertex
      ⟨.vertex, ThreeLoopQuiver.arrow i⟩ ⟨.vertex, ThreeLoopQuiver.arrow j⟩ =
    match i, j with
    | 0, 1 => -(p : k) • ofArrow (ThreeLoopQuiver.arrow 2)
    | 0, 2 => ((q : k) * (r : k)) • ofArrow (ThreeLoopQuiver.arrow 1)
    | 1, 0 => ofArrow (ThreeLoopQuiver.arrow 2)
    | 1, 2 => -((p : k) * (q : k) * (r : k)) • ofArrow (ThreeLoopQuiver.arrow 0)
    | 2, 0 => -(r : k) • ofArrow (ThreeLoopQuiver.arrow 1)
    | 2, 1 => ((p : k) * (q : k)) • ofArrow (ThreeLoopQuiver.arrow 0)
    | _, _ => 0 := by
  rw [superpotentialMatrixN_apply, quantumThreeSpaceSuperpotential_expand]
  simp only [map_sub, map_add, map_smul, threeLoop_leftDeriv3]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false, smul_zero, sub_zero, zero_sub,
      add_zero, zero_add, map_zero, threeLoop_leftDeriv2, neg_smul]

/-- **Non-vacuity witness**: over any nontrivial commutative ring `k`, `ω ≠ 0`. -/
theorem quantumThreeSpaceSuperpotential_ne_zero [Nontrivial k] (p q r : kˣ) :
    quantumThreeSpaceSuperpotential k p q r ≠ 0 := by
  intro h
  have h0 := congrArg (fun ω ↦
    superpotentialMatrixM k ThreeLoopQuiver ω (Equiv.refl ThreeLoopQuiver) .vertex
      ⟨.vertex, ThreeLoopQuiver.arrow 0⟩ ⟨.vertex, ThreeLoopQuiver.arrow 2⟩) h
  rw [quantumThreeSpace_superpotentialMatrixM_entry, superpotentialMatrixM_apply, map_zero,
    map_zero] at h0
  change ofArrow (ThreeLoopQuiver.arrow 1) = 0 at h0
  rw [ofArrow_eq_ofPath] at h0; exact (linearIndependent_ofPath k ThreeLoopQuiver).ne_zero _ h0

/-- **Negative witness**: over any nontrivial commutative ring `k`, `x * x * y` on `ThreeLoopQuiver`
is NOT a twisted superpotential for `μ = AlgEquiv.refl`. -/
theorem not_isTwistedSuperpotential_cubicMonomial [Nontrivial k] :
    ¬ IsTwistedSuperpotential
      (AlgEquiv.refl : pathAlgebra k ThreeLoopQuiver ≃ₐ[k] pathAlgebra k ThreeLoopQuiver) 3
      (ofArrow (ThreeLoopQuiver.arrow 0) * ofArrow (ThreeLoopQuiver.arrow 0) *
        ofArrow (ThreeLoopQuiver.arrow 1)) := by
  rintro ⟨-, hshift⟩
  rw [threeLoop_cyclicShift_triple, AlgEquiv.coe_refl, id_eq,
    show (-1 : k) ^ (3 - 1) = 1 by norm_num, one_smul] at hshift
  have hd := congrArg (leftTruncDeriv k (ThreeLoopQuiver.arrow 1)) hshift
  rw [leftTruncDeriv_ofArrow_mul_self, ← mul_assoc, vertexIdempotent_mul_ofArrow_self,
    threeLoop_leftDeriv3, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)] at hd
  rw [ofArrow_eq_ofPath (ThreeLoopQuiver.arrow 0), ofPath_mul_ofPath_of_comp] at hd
  exact (linearIndependent_ofPath k ThreeLoopQuiver).ne_zero _ hd
end Witnesses

end TauCeti.PathAlgebra
