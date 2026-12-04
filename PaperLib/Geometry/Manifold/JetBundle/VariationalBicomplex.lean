module

public import PaperLib.Geometry.Manifold.JetBundle.InfiniteJetRing
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Variational Bicomplex on Infinite Jet Spaces

Vertical differential forms $\Omega^{0,\bullet}(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$ on the
infinite jet space of maps $\mathbb{R}^m \to \mathbb{R}^q$:

1. **Contact algebra**: `Manifold.ContactGen`, order-graded lexicographical linear order
   `Manifold.instLinearOrderContactGen`, `Manifold.ContactOneForm`,
   `Manifold.contactOneFormBasis`, `Manifold.ContactAlgebra`, `Manifold.contactAlgBasis`,
   `Manifold.contactForm`, `Manifold.TopVertForm`.
2. **Contraction**: `Manifold.contactContract`, degree lowering, support vanishing, and
   `Manifold.sum_contactForm_mul_contactContract`.
3. **Derivations**: `Manifold.coeffTotalDeriv`, `Manifold.shiftDeriv` (via
   `ExteriorAlgebra.lift` into `TrivSqZeroExt`), and `Manifold.formTotalDeriv`, with Leibniz,
   Schwarz, degree, and commutator identities.
4. **Iterated operators**: `Manifold.iteratedFormTotalDeriv`,
   `Manifold.signedIteratedFormTotalDeriv`, `Manifold.iteratedShiftDeriv`,
   `Manifold.signedIteratedShiftDeriv`, multi-index Leibniz rules, and order-shift support bounds.
5. **Vertical exterior derivative**: `Manifold.vertDeriv`, degree raising, $d_V^2 = 0$, and
   $d_V \circ D_j = D_j \circ d_V$.
-/

public section

namespace Manifold

/-! ### 1. Contact form generators and exterior algebra -/

section ContactAlgebraSetup

/-- Generator $\theta^\alpha_I$ of the contact module over $C^\infty(J^\infty(\mathbb{R}^m,
\mathbb{R}^q))$, indexed by fiber $\alpha \in \mathrm{Fin}\, q$ and multi-index
$I \in \mathbb{N}_0^m$. -/
@[ext] structure ContactGen (m q : ℕ) : Type where
  /-- Dependent variable (fiber) index $\alpha \in \mathrm{Fin}\, q$. -/
  fiber : Fin q
  /-- Jet derivative multi-index $I \in \mathbb{N}_0^m$. -/
  jet : MultiIndex m
  deriving DecidableEq
/-- Differential order $|I|$ of a contact generator $\theta^\alpha_I$. -/
@[expose] def ContactGen.order {m q : ℕ} (g : ContactGen m q) : ℕ := MultiIndex.degree g.jet
/-- Differential order of a generator constructed from `(α, I)`. -/
@[simp] theorem ContactGen.order_mk {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    (⟨α, I⟩ : ContactGen m q).order = MultiIndex.degree I := rfl
/-- Coordinate shift $\theta^\alpha_I \mapsto \theta^\alpha_{I + e_j}$ along base direction $j$. -/
@[expose] def ContactGen.shift {m q : ℕ} (j : Fin m) (g : ContactGen m q) : ContactGen m q :=
  ⟨g.fiber, g.jet + Pi.single j 1⟩
/-- Fiber index is preserved by `ContactGen.shift`. -/
@[simp] theorem ContactGen.shift_fiber {m q : ℕ} (j : Fin m) (g : ContactGen m q) :
    (g.shift j).fiber = g.fiber := rfl
/-- Jet multi-index after `ContactGen.shift j`. -/
@[simp] theorem ContactGen.shift_jet {m q : ℕ} (j : Fin m) (g : ContactGen m q) :
    (g.shift j).jet = g.jet + Pi.single j 1 := rfl
/-- Shifting a contact generator increments its differential order by `1`. -/
@[simp] theorem ContactGen.order_shift {m q : ℕ} (j : Fin m) (g : ContactGen m q) :
    (g.shift j).order = g.order + 1 := by simp [ContactGen.order]
/-- `ContactGen.shift j` is injective. -/
theorem ContactGen.shift_injective {m q : ℕ} (j : Fin m) :
    Function.Injective (ContactGen.shift (m := m) (q := q) j) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [ContactGen.shift, ContactGen.mk.injEq] at h
  exact ContactGen.ext h.1 (add_right_cancel h.2)
/-- Zero-order contact generator $\theta^\alpha_0$ for fiber $\alpha \in \mathrm{Fin}\, q$. -/
@[expose] def ContactGen.zero {m q : ℕ} (α : Fin q) : ContactGen m q := ⟨α, 0⟩
/-- Differential order of `ContactGen.zero α` is `0`. -/
@[simp] theorem ContactGen.order_zero {m q : ℕ} (α : Fin q) :
    (ContactGen.zero (m := m) α).order = 0 := by simp [ContactGen.order, ContactGen.zero]
/-- Order-graded lexicographical linear order on `ContactGen m q`: lower differential order
precedes higher order, breaking ties lexicographically by `(fiber, jet)`. -/
noncomputable instance instLinearOrderContactGen (m q : ℕ) : LinearOrder (ContactGen m q) :=
  let key : ContactGen m q → ℕ ×ₗ (Fin q ×ₗ Lex (MultiIndex m)) :=
    fun g ↦ toLex (g.order, toLex (g.fiber, toLex g.jet))
  let hkinj : Function.Injective key := fun _ _ h ↦ by
    have h2 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    exact ContactGen.ext h2.1 (toLex.injective h2.2)
  let base := LinearOrder.lift' key hkinj
  { base with toDecidableEq := inferInstance
              compare_eq_compareOfLessAndEq := fun a b ↦ by
                convert base.compare_eq_compareOfLessAndEq a b }
/-- Strict inequality of differential orders implies strict inequality in `ContactGen m q`. -/
theorem ContactGen.lt_of_order_lt {m q : ℕ} {g₁ g₂ : ContactGen m q}
    (h : g₁.order < g₂.order) : g₁ < g₂ := Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
/-- Every contact generator of positive order strictly exceeds every zero-order generator. -/
theorem ContactGen.zero_lt_of_order_pos {m q : ℕ} (α : Fin q) {g : ContactGen m q}
    (hg : 0 < g.order) : ContactGen.zero α < g := ContactGen.lt_of_order_lt (by simpa using hg)
/-- Module of vertical $1$-forms $\Omega^{0,1}(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$, realized as
finitely supported `JetSmoothRing m q`-linear combinations of contact generators. -/
abbrev ContactOneForm (m q : ℕ) : Type := ContactGen m q →₀ JetSmoothRing m q
/-- Canonical basis $\{\theta^\alpha_I\}$ of `ContactOneForm m q` over `JetSmoothRing m q`. -/
noncomputable def contactOneFormBasis (m q : ℕ) :
    Module.Basis (ContactGen m q) (JetSmoothRing m q) (ContactOneForm m q) :=
  Finsupp.basisSingleOne
/-- Evaluation of `contactOneFormBasis` on a generator. -/
@[simp] theorem contactOneFormBasis_apply (m q : ℕ) (g : ContactGen m q) :
    contactOneFormBasis m q g = Finsupp.single g 1 := by simp [contactOneFormBasis]
/-- Coordinate projection of `contactOneFormBasis` on a contact $1$-form. -/
theorem contactOneFormBasis_coord_apply (m q : ℕ) (g : ContactGen m q)
    (v : ContactOneForm m q) : (contactOneFormBasis m q).coord g v = v g := by
  simp [contactOneFormBasis]
/-- Exterior algebra $\Omega^{0,\bullet}(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$ of vertical
differential forms over `JetSmoothRing m q`. -/
abbrev ContactAlgebra (m q : ℕ) : Type :=
  ExteriorAlgebra (JetSmoothRing m q) (ContactOneForm m q)
/-- Canonical exterior basis indexed by `Finset (ContactGen m q)`. -/
noncomputable def contactAlgBasis (m q : ℕ) :
    Module.Basis (Finset (ContactGen m q)) (JetSmoothRing m q) (ContactAlgebra m q) :=
  (contactOneFormBasis m q).ExteriorAlgebra
/-- Defining formula for `contactAlgBasis`. -/
theorem contactAlgBasis_def (m q : ℕ) :
    contactAlgBasis m q = (contactOneFormBasis m q).ExteriorAlgebra := by rfl
/-- Basic vertical contact $1$-form $\theta^\alpha_I \in \Omega^{0,1}(J^\infty)$. -/
noncomputable def contactForm {m q : ℕ} (α : Fin q) (I : MultiIndex m) : ContactAlgebra m q :=
  ExteriorAlgebra.ι (JetSmoothRing m q) (Finsupp.single ⟨α, I⟩ 1)
/-- Defining formula for `contactForm`. -/
theorem contactForm_def {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    contactForm (m := m) (q := q) α I =
      ExteriorAlgebra.ι (JetSmoothRing m q) (Finsupp.single ⟨α, I⟩ 1) := by rfl
private theorem basis_sum_repr {m q : ℕ} (ω : ContactAlgebra m q) :
    ∑ S ∈ ((contactAlgBasis m q).repr ω).support,
      (contactAlgBasis m q).repr ω S • contactAlgBasis m q S = ω := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
    (contactAlgBasis m q).linearCombination_repr ω
private theorem repr_sum_apply {m q : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ContactAlgebra m q) (T : Finset (ContactGen m q)) :
    (contactAlgBasis m q).repr (∑ x ∈ s, f x) T =
      ∑ x ∈ s, (contactAlgBasis m q).repr (f x) T := by
  classical
  rw [map_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]
/-- Left multiplication of a basis form by a generator $\theta_g$. -/
theorem contactForm_mul_basis {m q : ℕ} (g : ContactGen m q)
    (S : Finset (ContactGen m q)) :
    contactForm g.fiber g.jet * contactAlgBasis m q S =
      if g ∈ S then 0 else TauCeti.ExteriorAlgebra.basisEraseSign g (insert g S) •
        contactAlgBasis m q (insert g S) := by
  rw [contactForm_def, ← contactOneFormBasis_apply, contactAlgBasis]
  exact TauCeti.ExteriorAlgebra.ι_mul_basis (contactOneFormBasis m q) g S
/-- Support characterization of `contactForm g.fiber g.jet * contactAlgBasis m q S`. -/
theorem mem_support_contactForm_mul_basis {m q : ℕ} {g : ContactGen m q}
    {S T : Finset (ContactGen m q)}
    (h : T ∈ ((contactAlgBasis m q).repr
      (contactForm g.fiber g.jet * contactAlgBasis m q S)).support) :
    g ∉ S ∧ T = insert g S := by
  rw [contactForm_mul_basis] at h; split_ifs at h with hg
  · simp at h
  · rw [map_zsmul_unit, Units.smul_def, Module.Basis.repr_self, Finsupp.mem_support_iff] at h
    exact ⟨hg, by by_contra hne; exact h (by simp [hne])⟩
/-- Inductive insertion formula for `contactAlgBasis m q (insert g S)`. -/
theorem contactAlgBasis_insert {m q : ℕ} {g : ContactGen m q}
    {S : Finset (ContactGen m q)} (hg : g ∉ S) :
    contactAlgBasis m q (insert g S) = TauCeti.ExteriorAlgebra.basisEraseSign g (insert g S) •
      (contactForm g.fiber g.jet * contactAlgBasis m q S) := by
  have h := contactForm_mul_basis g S; simp only [hg, ↓reduceIte] at h; rw [h, ← mul_smul]
  rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign g (insert g S)) with hu | hu
  · rw [hu]; simp
  · rw [hu]; simp
private theorem ι_mul_ι_add_ι_mul_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : M) : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v +
      ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u = 0 := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h; exact h
/-- The exterior basis element on the empty set is `1`. -/
@[simp] theorem contactAlgBasis_empty (m q : ℕ) : contactAlgBasis m q ∅ = 1 := by
  simp [contactAlgBasis, Module.Basis.exteriorAlgebra_eq_prod_map_sort]
/-- The exterior basis element on a singleton `{⟨α, I⟩}` is `contactForm α I`. -/
@[simp] theorem contactAlgBasis_singleton {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    contactAlgBasis m q {⟨α, I⟩} = contactForm α I := by
  rw [contactAlgBasis, TauCeti.ExteriorAlgebra.basis_singleton, contactOneFormBasis_apply,
    contactForm_def]
/-- Wedge square of any basic contact $1$-form vanishes. -/
@[simp] theorem contactForm_mul_self {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    contactForm (m := m) (q := q) α I * contactForm α I = 0 := ExteriorAlgebra.ι_sq_zero _
/-- Skew-commutativity of basic contact $1$-forms. -/
theorem contactForm_mul_comm {m q : ℕ} (α β : Fin q) (I J : MultiIndex m) :
    contactForm (m := m) (q := q) α I * contactForm β J = -(contactForm β J * contactForm α I) :=
  eq_neg_of_add_eq_zero_left (ι_mul_ι_add_ι_mul_ι _ _)
/-- Every basic contact $1$-form lies in the first exterior power. -/
theorem contactForm_mem_exteriorPower_one {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    contactForm (m := m) (q := q) α I ∈ ⋀[JetSmoothRing m q]^1 (ContactOneForm m q) :=
  TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
/-- Every exterior basis element `contactAlgBasis m q S` lies in `⋀^S.card`. -/
theorem contactAlgBasis_mem_exteriorPower {m q : ℕ} (S : Finset (ContactGen m q)) :
    contactAlgBasis m q S ∈ ⋀[JetSmoothRing m q]^S.card (ContactOneForm m q) := by
  rw [contactAlgBasis, ExteriorAlgebra.basis_eq_coe_basis (contactOneFormBasis m q)
    (⟨S, rfl⟩ : Set.powersetCard (ContactGen m q) S.card)]; exact SetLike.coe_mem _
/-- A vertical form lies in `⋀^s` iff every basis coordinate with `S.card ≠ s` vanishes. -/
theorem mem_exteriorPower_iff_repr_eq_zero {m q s : ℕ} (ω : ContactAlgebra m q) :
    ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) ↔
      ∀ S : Finset (ContactGen m q), S.card ≠ s → (contactAlgBasis m q).repr ω S = 0 := by
  refine ⟨fun hω S hSs ↦ ?_, fun hzero ↦ ?_⟩
  · by_contra hnz
    let r := (contactAlgBasis m q).repr ω
    let P : ℕ → Submodule (JetSmoothRing m q) (ContactAlgebra m q) :=
      fun n ↦ ⋀[JetSmoothRing m q]^n (ContactOneForm m q)
    let eval : (DirectSum ℕ fun n ↦ P n) →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
      (P S.card).subtype.comp (DirectSum.component (JetSmoothRing m q) ℕ (fun n ↦ P n) S.card)
    have hLHS : eval (DirectSum.decomposeLinearEquiv P ω) = 0 := by
      change ((DirectSum.decompose P ω) S.card : ContactAlgebra m q) = 0
      rw [DirectSum.decompose_of_mem P hω, DirectSum.of_apply]
      split_ifs with h <;> [exact absurd h.symm hSs; rfl]
    have hRHS : eval (DirectSum.decomposeLinearEquiv P ω) =
        ∑ T ∈ r.support.filter (·.card = S.card), r T • contactAlgBasis m q T := by
      conv_lhs => rw [← basis_sum_repr ω, map_sum, map_sum]
      have hterm : ∀ T ∈ r.support,
          eval (DirectSum.decomposeLinearEquiv P (r T • contactAlgBasis m q T)) =
            if T.card = S.card then r T • contactAlgBasis m q T else 0 := fun T _ ↦ by
        rw [map_smul, map_smul]; change r T • ((DirectSum.decompose P (contactAlgBasis m q T))
          S.card : ContactAlgebra m q) = _
        rw [DirectSum.decompose_of_mem P (contactAlgBasis_mem_exteriorPower T), DirectSum.of_apply]
        split_ifs with hTS
        · have hcoe : ∀ {a b : ℕ} (h : a = b) (x : P a),
              ((Eq.recOn h x : P b) : ContactAlgebra m q) = x := fun h x ↦ by cases h; rfl
          rw [hcoe hTS]
        · rw [ZeroMemClass.coe_zero, smul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    exact hnz <| (linearIndependent_iff'.mp (contactAlgBasis m q).linearIndependent)
      (r.support.filter (·.card = S.card)) (fun T ↦ r T) (hRHS.symm.trans hLHS) S
      (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz, rfl⟩)
  · rw [← basis_sum_repr ω]; refine Submodule.sum_mem _ fun S hS ↦ ?_
    have hcard : S.card = s := by_contra fun hne ↦ (Finsupp.mem_support_iff.mp hS) (hzero S hne)
    rw [← hcard]; exact Submodule.smul_mem _ _ (contactAlgBasis_mem_exteriorPower S)
/-- Module of homogeneous vertical $s$-forms $\Omega^{0,s}(J^\infty(\mathbb{R}^m, \mathbb{R}^q)) =
\bigwedge^s(\Omega^{0,1})$ over `JetSmoothRing m q`. -/
abbrev TopVertForm (m q s : ℕ) : Type := ⋀[JetSmoothRing m q]^s (ContactOneForm m q)

end ContactAlgebraSetup

/-! ### 2. Interior contraction -/

section Contraction
/-- Interior contraction $i_{\alpha, I} = \iota_{\partial/\partial u^\alpha_I}$ on
`ContactAlgebra m q`. -/
noncomputable def contactContract {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
  CliffordAlgebra.contractLeft (Q := 0) ((contactOneFormBasis m q).coord ⟨α, I⟩)
/-- Defining formula for `contactContract`. -/
theorem contactContract_def {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    contactContract (m := m) (q := q) α I =
      CliffordAlgebra.contractLeft (Q := 0) ((contactOneFormBasis m q).coord ⟨α, I⟩) := by rfl
/-- Contraction of a basic contact $1$-form yields the Kronecker delta $\delta_{\alpha\beta}
\delta_{IJ}$. -/
@[simp] theorem contactContract_contactForm {m q : ℕ} (α β : Fin q) (I J : MultiIndex m) :
    contactContract α I (contactForm (m := m) (q := q) β J) =
      if β = α ∧ J = I then 1 else 0 := by
  rw [contactContract_def, contactForm_def, ← contactOneFormBasis_apply,
    CliffordAlgebra.contractLeft_ι, contactOneFormBasis_coord_apply, contactOneFormBasis_apply,
    Finsupp.single_apply]
  by_cases h2 : β = α ∧ J = I
  · rcases h2 with ⟨rfl, rfl⟩; simp
  · have h1 : (⟨β, J⟩ : ContactGen m q) ≠ ⟨α, I⟩ := fun h ↦ h2 (by cases h; exact ⟨rfl, rfl⟩)
    simp [h1, h2]
/-- Action of `contactContract` on an exterior basis element `contactAlgBasis m q S`. -/
theorem contactContract_basis {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (S : Finset (ContactGen m q)) :
    contactContract α I (contactAlgBasis m q S) =
      if ⟨α, I⟩ ∈ S then
        TauCeti.ExteriorAlgebra.basisEraseSign ⟨α, I⟩ S • contactAlgBasis m q (S.erase ⟨α, I⟩)
      else 0 := by
  rw [contactContract_def, contactAlgBasis]
  exact TauCeti.ExteriorAlgebra.contractLeft_coord_basis (contactOneFormBasis m q) ⟨α, I⟩ S
/-- Contraction of `contactAlgBasis m q S` vanishes whenever `⟨α, I⟩ ∉ S`. -/
theorem contactContract_basis_of_not_mem {m q : ℕ} {α : Fin q} {I : MultiIndex m}
    {S : Finset (ContactGen m q)} (h : ⟨α, I⟩ ∉ S) :
    contactContract α I (contactAlgBasis m q S) = 0 := by
  simp [contactContract_basis, h]
/-- Interior contraction lowers exterior degree from `s + 1` to `s`. -/
theorem contactContract_mem_exteriorPower {m q s : ℕ} (α : Fin q) (I : MultiIndex m)
    {ω : ContactAlgebra m q} (hω : ω ∈ ⋀[JetSmoothRing m q]^(s + 1) (ContactOneForm m q)) :
    contactContract α I ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) :=
  TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hω
/-- Interior contraction vanishes if `⟨α, I⟩` appears in no basis set of the support of `ω`. -/
theorem contactContract_eq_zero_of_not_mem_support {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    {ω : ContactAlgebra m q} (h : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, ⟨α, I⟩ ∉ S) :
    contactContract α I ω = 0 := by
  rw [← basis_sum_repr ω, map_sum]; exact Finset.sum_eq_zero fun S hS ↦ by
    rw [map_smul, contactContract_basis_of_not_mem (h S hS), smul_zero]
/-- Euler degree identity on vertical $s$-forms: for $\omega \in \Omega^{0,s}(J^\infty)$ supported
inside $T$, $\sum_{g \in T} \theta^g \wedge i_g \omega = s \cdot \omega$. -/
theorem sum_contactForm_mul_contactContract {m q s : ℕ} {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) (T : Finset (ContactGen m q))
    (hT : ∀ S ∈ ((contactAlgBasis m q).repr ω).support, S ⊆ T) :
    ∑ g ∈ T, contactForm g.fiber g.jet * contactContract g.fiber g.jet ω = (s : ℝ) • ω := by
  let r := (contactAlgBasis m q).repr ω
  have hterm : ∀ g ∈ T, contactForm g.fiber g.jet * contactContract g.fiber g.jet ω =
      ∑ S ∈ r.support, r S •
        (contactForm g.fiber g.jet * contactContract g.fiber g.jet (contactAlgBasis m q S)) := by
    intro g _; conv_lhs => rw [← basis_sum_repr ω]; rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, mul_smul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hsum_eq : (∑ S ∈ r.support, ∑ g ∈ T, r S • (contactForm g.fiber g.jet *
        contactContract g.fiber g.jet (contactAlgBasis m q S))) =
      ∑ S ∈ r.support, s • (r S • contactAlgBasis m q S) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [← Finset.smul_sum]
    have hg : ∀ g ∈ T, contactForm g.fiber g.jet *
        contactContract g.fiber g.jet (contactAlgBasis m q S) =
        if g ∈ S then contactAlgBasis m q S else 0 := fun g _ ↦ by
      rw [contactForm_def, ← contactOneFormBasis_apply, contactContract_def, contactAlgBasis]
      exact TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis (contactOneFormBasis m q) g S
    have hcard : S.card = s := by_contra fun hne ↦
      (Finsupp.mem_support_iff.mp hS) ((mem_exteriorPower_iff_repr_eq_zero ω).mp hω S hne)
    rw [Finset.sum_congr rfl hg, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hT S hS), hcard, smul_comm]
  rw [hsum_eq, ← Finset.smul_sum, basis_sum_repr ω, Nat.cast_smul_eq_nsmul]

end Contraction

/-! ### 3. Coefficient total derivative, shift derivation, and form total derivative -/

section TotalAndShiftDerivations
/-- Coefficient total derivative $D_j^{\mathrm{coeff}}$ on `ContactAlgebra m q`, applying
`totalDerivOp j` to each `contactAlgBasis` coordinate. -/
noncomputable def coeffTotalDeriv {m q : ℕ} (j : Fin m) :
    ContactAlgebra m q →ₗ[ℝ] ContactAlgebra m q :=
  ((contactAlgBasis m q).repr.symm.restrictScalars ℝ).comp
    ((Finsupp.mapRange.linearMap (totalDerivOp (m := m) (q := q) j)).comp
      ((contactAlgBasis m q).repr.toLinearMap.restrictScalars ℝ))
private theorem repr_coeffTotalDeriv {m q : ℕ} (j : Fin m) (ω : ContactAlgebra m q)
    (S : Finset (ContactGen m q)) :
    (contactAlgBasis m q).repr (coeffTotalDeriv j ω) S =
      totalDerivOp j ((contactAlgBasis m q).repr ω S) := by simp [coeffTotalDeriv]
/-- Action of `coeffTotalDeriv j` on `f • contactAlgBasis m q S`. -/
@[simp] theorem coeffTotalDeriv_smul_basis {m q : ℕ} (j : Fin m) (f : JetSmoothRing m q)
    (S : Finset (ContactGen m q)) :
    coeffTotalDeriv j (f • contactAlgBasis m q S) = totalDerivOp j f • contactAlgBasis m q S := by
  apply (contactAlgBasis m q).repr.injective; ext T
  rw [repr_coeffTotalDeriv, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]; split_ifs <;> simp
/-- `coeffTotalDeriv j` annihilates every exterior basis element `contactAlgBasis m q S`. -/
@[simp] theorem coeffTotalDeriv_basis {m q : ℕ} (j : Fin m) (S : Finset (ContactGen m q)) :
    coeffTotalDeriv j (contactAlgBasis m q S) = 0 := by simpa using coeffTotalDeriv_smul_basis j 1 S
/-- `coeffTotalDeriv j` annihilates `1`. -/
@[simp] theorem coeffTotalDeriv_one {m q : ℕ} (j : Fin m) :
    coeffTotalDeriv j (1 : ContactAlgebra m q) = 0 := by
  rw [← contactAlgBasis_empty, coeffTotalDeriv_basis]
/-- `coeffTotalDeriv j` annihilates every basic contact $1$-form `contactForm α I`. -/
@[simp] theorem coeffTotalDeriv_contactForm {m q : ℕ} (j : Fin m) (α : Fin q) (I : MultiIndex m) :
    coeffTotalDeriv j (contactForm (m := m) (q := q) α I) = 0 := by
  rw [← contactAlgBasis_singleton, coeffTotalDeriv_basis]
/-- Leibniz rule for `coeffTotalDeriv j` under `JetSmoothRing m q` scalar multiplication. -/
theorem coeffTotalDeriv_smul_ring {m q : ℕ} (j : Fin m) (f : JetSmoothRing m q)
    (ω : ContactAlgebra m q) :
    coeffTotalDeriv j (f • ω) = totalDerivOp j f • ω + f • coeffTotalDeriv j ω := by
  apply (contactAlgBasis m q).repr.injective; ext S; simp [repr_coeffTotalDeriv, totalDerivOp_mul]
private theorem coeffTotalDeriv_basis_mul {m q : ℕ} (j : Fin m) (S T : Finset (ContactGen m q)) :
    coeffTotalDeriv j (contactAlgBasis m q S * contactAlgBasis m q T) = 0 := by
  let S' : Set.powersetCard (ContactGen m q) S.card := ⟨S, rfl⟩
  let T' : Set.powersetCard (ContactGen m q) T.card := ⟨T, rfl⟩
  change coeffTotalDeriv j ((contactOneFormBasis m q).ExteriorAlgebra S' *
    (contactOneFormBasis m q).ExteriorAlgebra T') = 0
  by_cases hdisj : Disjoint S'.val T'.val
  · rw [ExteriorAlgebra.basis_mul_of_disjoint (contactOneFormBasis m q) S' T' hdisj,
      map_zsmul_unit, ← contactAlgBasis, coeffTotalDeriv_basis, smul_zero]
  · rw [ExteriorAlgebra.basis_mul_of_not_disjoint (contactOneFormBasis m q) S' T' hdisj, map_zero]
/-- `coeffTotalDeriv j` is an $\mathbb{R}$-linear derivation on `ContactAlgebra m q`. -/
theorem coeffTotalDeriv_mul {m q : ℕ} (j : Fin m) (ω₁ ω₂ : ContactAlgebra m q) :
    coeffTotalDeriv j (ω₁ * ω₂) = coeffTotalDeriv j ω₁ * ω₂ + ω₁ * coeffTotalDeriv j ω₂ := by
  let r₁ := (contactAlgBasis m q).repr ω₁; let r₂ := (contactAlgBasis m q).repr ω₂
  have hsum (ω : ContactAlgebra m q) :
      (∑ S ∈ ((contactAlgBasis m q).repr ω).support,
        totalDerivOp j ((contactAlgBasis m q).repr ω S) • contactAlgBasis m q S) =
      coeffTotalDeriv j ω := by
    conv_rhs => rw [← basis_sum_repr ω]
    rw [map_sum]; exact Finset.sum_congr rfl fun S _ ↦ (coeffTotalDeriv_smul_basis j _ S).symm
  have hmul (S T : Finset (ContactGen m q)) :
      coeffTotalDeriv j ((r₁ S • contactAlgBasis m q S) * (r₂ T • contactAlgBasis m q T)) =
        (totalDerivOp j (r₁ S) • contactAlgBasis m q S) * (r₂ T • contactAlgBasis m q T) +
          (r₁ S • contactAlgBasis m q S) * (totalDerivOp j (r₂ T) • contactAlgBasis m q T) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, coeffTotalDeriv_smul_ring,
      coeffTotalDeriv_basis_mul, smul_zero, add_zero, totalDerivOp_mul, add_smul, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (r₁ S)]
  conv_lhs => rw [← basis_sum_repr ω₁, ← basis_sum_repr ω₂, Finset.sum_mul_sum, map_sum]
  rw [Finset.sum_congr rfl fun S _ ↦
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun T _ ↦ hmul S T)]
  simp_rw [Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, basis_sum_repr ω₁, basis_sum_repr ω₂,
    hsum ω₁, hsum ω₂]
/-- Coefficient total derivatives commute. -/
theorem coeffTotalDeriv_comm {m q : ℕ} (i j : Fin m) (ω : ContactAlgebra m q) :
    coeffTotalDeriv i (coeffTotalDeriv j ω) = coeffTotalDeriv j (coeffTotalDeriv i ω) := by
  apply (contactAlgBasis m q).repr.injective; ext S; simp [repr_coeffTotalDeriv, totalDerivOp_comm]
/-- `coeffTotalDeriv j` preserves homogeneous vertical degree. -/
theorem coeffTotalDeriv_mem_exteriorPower {m q s : ℕ} (j : Fin m) {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    coeffTotalDeriv j ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) := by
  rw [mem_exteriorPower_iff_repr_eq_zero] at hω ⊢
  intro S hS; rw [repr_coeffTotalDeriv, hω S hS, totalDerivOp_zero]
/-- `contactContract α I` commutes with `coeffTotalDeriv j`. -/
theorem contactContract_coeffTotalDeriv {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (j : Fin m) (ω : ContactAlgebra m q) :
    contactContract α I (coeffTotalDeriv j ω) = coeffTotalDeriv j (contactContract α I ω) := by
  conv_lhs => rw [← basis_sum_repr ω, map_sum, map_sum]
  conv_rhs => rw [← basis_sum_repr ω, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeffTotalDeriv_smul_basis, map_smul, map_smul, contactContract_def, contactAlgBasis,
    TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs
  · rw [← contactAlgBasis, smul_comm ((contactAlgBasis m q).repr ω S), map_zsmul_unit,
      coeffTotalDeriv_smul_basis, smul_comm]
  · simp

private noncomputable def shiftOneForm {m q : ℕ} (j : Fin m) :
    ContactOneForm m q →ₗ[JetSmoothRing m q] ContactOneForm m q :=
  (contactOneFormBasis m q).constr (JetSmoothRing m q) fun g ↦ contactOneFormBasis m q (g.shift j)

private theorem shiftOneForm_apply {m q : ℕ} (j : Fin m) (g : ContactGen m q) :
    shiftOneForm j (Finsupp.single g 1) = Finsupp.single (g.shift j) 1 := by
  rw [← contactOneFormBasis_apply, shiftOneForm, Module.Basis.constr_basis,
    contactOneFormBasis_apply]

private noncomputable def shiftLiftAlgHom {m q : ℕ} (j : Fin m) :
    ContactAlgebra m q →ₐ[JetSmoothRing m q]
      TrivSqZeroExt (ContactAlgebra m q) (ContactAlgebra m q) :=
  ExteriorAlgebra.lift (JetSmoothRing m q)
    ⟨((TrivSqZeroExt.inlAlgHom (JetSmoothRing m q) (ContactAlgebra m q)
          (ContactAlgebra m q)).toLinearMap.comp (ExteriorAlgebra.ι (JetSmoothRing m q))) +
        ((TrivSqZeroExt.inrHom (ContactAlgebra m q) (ContactAlgebra m q)).restrictScalars
          (JetSmoothRing m q)).comp ((ExteriorAlgebra.ι (JetSmoothRing m q)).comp (shiftOneForm j)),
      fun v ↦ by
        ext
        · simp
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
            LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            TrivSqZeroExt.inlAlgHom_apply, LinearMap.restrictScalars_apply,
            TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero, add_zero,
            zero_add, smul_eq_mul, op_smul_eq_mul]
          exact ι_mul_ι_add_ι_mul_ι _ _⟩

private theorem shiftLiftAlgHom_fst {m q : ℕ} (j : Fin m) (ω : ContactAlgebra m q) :
    (shiftLiftAlgHom j ω).fst = ω := by
  have hcomp :
      (TrivSqZeroExt.fstHom (JetSmoothRing m q) (ContactAlgebra m q) (ContactAlgebra m q)).comp
        (shiftLiftAlgHom j) = AlgHom.id (JetSmoothRing m q) (ContactAlgebra m q) := by
    apply ExteriorAlgebra.hom_ext; refine LinearMap.ext fun v ↦ ?_; simp [shiftLiftAlgHom]
  exact AlgHom.congr_fun hcomp ω

/-- Shift derivation $\partial_T^j$ on `ContactAlgebra m q`, constructed via `ExteriorAlgebra.lift`
into `TrivSqZeroExt (ContactAlgebra m q) (ContactAlgebra m q)`. -/
noncomputable def shiftDeriv {m q : ℕ} (j : Fin m) :
    ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q where
  toFun ω := (shiftLiftAlgHom j ω).snd
  map_add' ω₁ ω₂ := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' f ω := by rw [map_smul, TrivSqZeroExt.snd_smul]; rfl

/-- `shiftDeriv j` annihilates `1`. -/
@[simp] theorem shiftDeriv_one {m q : ℕ} (j : Fin m) :
    shiftDeriv j (1 : ContactAlgebra m q) = 0 := by
  change (shiftLiftAlgHom j 1).snd = 0; rw [map_one, TrivSqZeroExt.snd_one]
/-- `shiftDeriv j` annihilates scalars `algebraMap (JetSmoothRing m q) (ContactAlgebra m q) f`. -/
@[simp] theorem shiftDeriv_algebraMap {m q : ℕ} (j : Fin m) (f : JetSmoothRing m q) :
    shiftDeriv j (algebraMap (JetSmoothRing m q) (ContactAlgebra m q) f) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, shiftDeriv_one, smul_zero]
/-- `shiftDeriv j` shifts the multi-index of a basic contact $1$-form by `Pi.single j 1`. -/
@[simp] theorem shiftDeriv_contactForm {m q : ℕ} (j : Fin m) (α : Fin q) (I : MultiIndex m) :
    shiftDeriv j (contactForm (m := m) (q := q) α I) = contactForm α (I + Pi.single j 1) := by
  simp [shiftDeriv, shiftLiftAlgHom, ExteriorAlgebra.lift_ι_apply, contactForm_def,
    shiftOneForm_apply, ContactGen.shift]
/-- `shiftDeriv j` is a `JetSmoothRing m q`-linear derivation on `ContactAlgebra m q`. -/
theorem shiftDeriv_mul {m q : ℕ} (j : Fin m) (ω₁ ω₂ : ContactAlgebra m q) :
    shiftDeriv j (ω₁ * ω₂) = shiftDeriv j ω₁ * ω₂ + ω₁ * shiftDeriv j ω₂ := by
  change (shiftLiftAlgHom j (ω₁ * ω₂)).snd =
    (shiftLiftAlgHom j ω₁).snd * ω₂ + ω₁ * (shiftLiftAlgHom j ω₂).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, shiftLiftAlgHom_fst, shiftLiftAlgHom_fst, add_comm]
  simp only [smul_eq_mul, op_smul_eq_mul]

private theorem eq_zero_of_derivation_contactForm {m q : ℕ}
    (D : ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q)
    (hmul : ∀ ω₁ ω₂, D (ω₁ * ω₂) = D ω₁ * ω₂ + ω₁ * D ω₂)
    (hgen : ∀ g : ContactGen m q, D (contactForm g.fiber g.jet) = 0) : D = 0 := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1; simp only [mul_one, one_mul] at h; exact left_eq_add.mp h
  have hv : ∀ v : ContactOneForm m q, D (ExteriorAlgebra.ι (JetSmoothRing m q) v) = 0 := fun v ↦ by
    rw [← (contactOneFormBasis m q).linearCombination_repr v, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_eq_zero fun g _ ↦ by
      rw [map_smul, map_smul, contactOneFormBasis_apply, ← contactForm_def, hgen g, smul_zero]
  let Φ : ContactAlgebra m q →ₐ[JetSmoothRing m q]
      TrivSqZeroExt (ContactAlgebra m q) (ContactAlgebra m q) :=
    { toFun := fun ω ↦ TrivSqZeroExt.inl ω + TrivSqZeroExt.inr (D ω)
      map_one' := by simp [h1]
      map_mul' := fun ω₁ ω₂ ↦ by ext <;> simp [TrivSqZeroExt.snd_mul, hmul, add_comm]
      map_zero' := by simp
      map_add' := fun ω₁ ω₂ ↦ by simp; abel
      commutes' := fun f ↦ by simp [Algebra.algebraMap_eq_smul_one, h1] }
  have hΦ : Φ = TrivSqZeroExt.inlAlgHom (JetSmoothRing m q) (ContactAlgebra m q)
      (ContactAlgebra m q) := ExteriorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
    change TrivSqZeroExt.inl (ExteriorAlgebra.ι (JetSmoothRing m q) v) +
        TrivSqZeroExt.inr (D (ExteriorAlgebra.ι (JetSmoothRing m q) v)) =
      TrivSqZeroExt.inl (ExteriorAlgebra.ι (JetSmoothRing m q) v)
    rw [hv v, TrivSqZeroExt.inr_zero, add_zero]
  exact LinearMap.ext fun ω ↦ by
    have h := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hΦ ω)
    change (TrivSqZeroExt.inl ω + TrivSqZeroExt.inr (D ω)).snd =
      (TrivSqZeroExt.inl ω).snd at h; simpa using h

/-- Shift derivations commute. -/
theorem shiftDeriv_comm {m q : ℕ} (i j : Fin m) (ω : ContactAlgebra m q) :
    shiftDeriv i (shiftDeriv j ω) = shiftDeriv j (shiftDeriv i ω) := by
  let D : ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
    (shiftDeriv i).comp (shiftDeriv j) - (shiftDeriv j).comp (shiftDeriv i)
  have hD : D = 0 := eq_zero_of_derivation_contactForm D
    (fun ω₁ ω₂ ↦ by
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, shiftDeriv_mul, map_add,
        sub_mul, mul_sub]; abel)
    (fun g ↦ by
      simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, shiftDeriv_contactForm,
        add_right_comm, sub_self])
  exact sub_eq_zero.mp (LinearMap.congr_fun hD ω)

private theorem shiftDeriv_basis_mem_exteriorPower {m q : ℕ} (j : Fin m)
    (S : Finset (ContactGen m q)) :
    shiftDeriv j (contactAlgBasis m q S) ∈ ⋀[JetSmoothRing m q]^S.card (ContactOneForm m q) := by
  induction S using Finset.induction_on with
  | empty => simp [zero_mem]
  | insert g S hg ih =>
    rw [contactAlgBasis_insert hg, map_zsmul_unit, shiftDeriv_mul, shiftDeriv_contactForm,
      Finset.card_insert_of_notMem hg]
    have hsum : contactForm g.fiber (g.jet + Pi.single j 1) * contactAlgBasis m q S +
        contactForm g.fiber g.jet * shiftDeriv j (contactAlgBasis m q S) ∈
        ⋀[JetSmoothRing m q]^(S.card + 1) (ContactOneForm m q) := by
      rw [contactForm_def, contactForm_def]
      exact add_mem
        (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ (contactAlgBasis_mem_exteriorPower S))
        (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _ ih)
    rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign g (insert g S)) with hu | hu
    · rw [hu, one_smul]; exact hsum
    · rw [hu, Units.neg_smul, one_smul]; exact neg_mem hsum

/-- `shiftDeriv j` preserves homogeneous vertical degree. -/
theorem shiftDeriv_mem_exteriorPower {m q s : ℕ} (j : Fin m) {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    shiftDeriv j ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) := by
  rw [← basis_sum_repr ω, map_sum]; refine Submodule.sum_mem _ fun S hS ↦ ?_
  have hcard : S.card = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hS) ((mem_exteriorPower_iff_repr_eq_zero ω).mp hω S hne)
  rw [map_smul, ← hcard]; exact Submodule.smul_mem _ _ (shiftDeriv_basis_mem_exteriorPower j S)

private theorem coeffTotalDeriv_shiftDeriv_basis {m q : ℕ} (i j : Fin m)
    (S : Finset (ContactGen m q)) :
    coeffTotalDeriv i (shiftDeriv j (contactAlgBasis m q S)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert g S hg ih =>
    rw [contactAlgBasis_insert hg, map_zsmul_unit, shiftDeriv_mul, shiftDeriv_contactForm,
      map_zsmul_unit, map_add, coeffTotalDeriv_mul, coeffTotalDeriv_contactForm,
      coeffTotalDeriv_basis, coeffTotalDeriv_mul, coeffTotalDeriv_contactForm, ih]; simp

/-- `coeffTotalDeriv i` commutes with `shiftDeriv j`. -/
theorem coeffTotalDeriv_shiftDeriv_comm {m q : ℕ} (i j : Fin m) (ω : ContactAlgebra m q) :
    coeffTotalDeriv i (shiftDeriv j ω) = shiftDeriv j (coeffTotalDeriv i ω) := by
  rw [← basis_sum_repr ω]; simp_rw [map_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, coeffTotalDeriv_smul_ring, coeffTotalDeriv_shiftDeriv_basis, smul_zero, add_zero,
    coeffTotalDeriv_smul_basis, map_smul]

/-- Anti-derivation rule for `contactContract α I` applied to `contactForm β J * ω`. -/
theorem contactContract_contactForm_mul {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (β : Fin q) (J : MultiIndex m) (ω : ContactAlgebra m q) :
    contactContract α I (contactForm β J * ω) =
      (if β = α ∧ J = I then (1 : JetSmoothRing m q) else 0) • ω -
        contactForm β J * contactContract α I ω := by
  rw [contactContract_def, contactForm_def, CliffordAlgebra.contractLeft_ι_mul,
    contactOneFormBasis_coord_apply, Finsupp.single_apply]
  change ((if (⟨β, J⟩ : ContactGen m q) = ⟨α, I⟩ then (1 : JetSmoothRing m q) else 0) • ω) -
      contactForm β J * contactContract α I ω =
    (if β = α ∧ J = I then (1 : JetSmoothRing m q) else 0) • ω -
      contactForm β J * contactContract α I ω
  by_cases h2 : β = α ∧ J = I
  · rcases h2 with ⟨rfl, rfl⟩; simp
  · have h1 : (⟨β, J⟩ : ContactGen m q) ≠ ⟨α, I⟩ := fun h ↦ h2 (by cases h; exact ⟨rfl, rfl⟩)
    simp [h1, h2]

private theorem contactContract_shiftDeriv_basis {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (j : Fin m) (S : Finset (ContactGen m q)) :
    contactContract α I (shiftDeriv j (contactAlgBasis m q S)) =
      shiftDeriv j (contactContract α I (contactAlgBasis m q S)) +
        if 0 < I j then contactContract α (I - Pi.single j 1) (contactAlgBasis m q S) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [contactContract_def]
  | insert g S hg ih =>
    rw [contactAlgBasis_insert hg, map_zsmul_unit, shiftDeriv_mul, shiftDeriv_contactForm,
      map_zsmul_unit, map_zsmul_unit]
    have hcoeff :
        (if g.fiber = α ∧ g.jet + Pi.single j 1 = I then (1 : JetSmoothRing m q) else 0) =
        if 0 < I j then
          (if g.fiber = α ∧ g.jet = I - Pi.single j 1 then (1 : JetSmoothRing m q) else 0)
        else 0 := by
      by_cases hj : 0 < I j
      · have heq : (g.jet + Pi.single j 1 = I) ↔ (g.jet = I - Pi.single j 1) := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext k <;> have hk :=
            congrFun h k <;> by_cases hkj : k = j
          · subst hkj; simp at hk ⊢; omega
          · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hkj,
            add_zero] at hk ⊢; exact hk
          · subst hkj; simp at hk ⊢; omega
          · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hkj,
            add_zero] at hk ⊢; exact hk
        simp [hj, heq]
      · have hne : g.jet + Pi.single j 1 ≠ I := fun h ↦ by
          have := congrFun h j; simp at this; omega
        simp [hj, hne]
    by_cases hj : 0 < I j
    · simp only [hj, ↓reduceIte] at ih hcoeff ⊢
      rw [map_zsmul_unit, map_zsmul_unit, ← smul_add]; congr 1
      rw [map_add, contactContract_contactForm_mul, contactContract_contactForm_mul, ih,
        contactContract_contactForm_mul, map_sub, map_smul, shiftDeriv_mul, shiftDeriv_contactForm,
        hcoeff, contactContract_contactForm_mul, mul_add]; abel
    · simp only [hj, ↓reduceIte, add_zero] at ih hcoeff ⊢
      rw [map_zsmul_unit]; congr 1
      rw [map_add, contactContract_contactForm_mul, contactContract_contactForm_mul, ih,
        contactContract_contactForm_mul, map_sub, map_smul, shiftDeriv_mul, shiftDeriv_contactForm,
        hcoeff, zero_smul]; abel

/-- Commutator of interior contraction and `shiftDeriv`. -/
theorem contactContract_shiftDeriv {m q : ℕ} (α : Fin q) (I : MultiIndex m) (j : Fin m)
    (ω : ContactAlgebra m q) :
    contactContract α I (shiftDeriv j ω) = shiftDeriv j (contactContract α I ω) +
      if 0 < I j then contactContract α (I - Pi.single j 1) ω else 0 := by
  rw [← basis_sum_repr ω]; simp_rw [map_sum, map_smul]
  have hsum : (∑ S ∈ ((contactAlgBasis m q).repr ω).support,
        (contactAlgBasis m q).repr ω S •
          contactContract α I (shiftDeriv j (contactAlgBasis m q S))) =
      ∑ S ∈ ((contactAlgBasis m q).repr ω).support,
        ((contactAlgBasis m q).repr ω S •
            shiftDeriv j (contactContract α I (contactAlgBasis m q S)) +
          if 0 < I j then (contactAlgBasis m q).repr ω S •
            contactContract α (I - Pi.single j 1) (contactAlgBasis m q S) else 0) :=
    Finset.sum_congr rfl fun S _ ↦ by
      rw [contactContract_shiftDeriv_basis, smul_add]; split_ifs <;> simp
  rw [hsum, Finset.sum_add_distrib]; congr 1; split_ifs <;> simp

/-- Every basis set `T` in the support of `shiftDeriv j (contactAlgBasis m q S)` has the same
cardinality as `S` and total differential order `S.sum ContactGen.order + 1`. -/
theorem shiftDeriv_basis_support_order {m q : ℕ} (j : Fin m) {S T : Finset (ContactGen m q)}
    (hT : T ∈ ((contactAlgBasis m q).repr (shiftDeriv j (contactAlgBasis m q S))).support) :
    T.card = S.card ∧ T.sum ContactGen.order = S.sum ContactGen.order + 1 := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp at hT
  | insert g S hg ih =>
    rw [contactAlgBasis_insert hg, map_zsmul_unit, shiftDeriv_mul, shiftDeriv_contactForm,
      map_zsmul_unit] at hT
    have hadd : T ∈ ((contactAlgBasis m q).repr
        (contactForm g.fiber (g.jet + Pi.single j 1) * contactAlgBasis m q S +
          contactForm g.fiber g.jet * shiftDeriv j (contactAlgBasis m q S))).support := by
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign g (insert g S)) with hu|hu
      · rwa [hu, one_smul] at hT
      · rwa [hu, Units.neg_smul, one_smul, Finsupp.support_neg] at hT
    rw [map_add] at hadd
    rcases Finset.mem_union.mp (Finsupp.support_add hadd) with h1 | h2
    · obtain ⟨hmem, rfl⟩ := mem_support_contactForm_mul_basis (g := g.shift j) h1
      rw [Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem hg,
        Finset.sum_insert hmem, Finset.sum_insert hg, ContactGen.order_shift]
      exact ⟨rfl, by omega⟩
    · conv_lhs at h2 => rw [← basis_sum_repr (shiftDeriv j (contactAlgBasis m q S))]
      rw [Finset.mul_sum] at h2; have hnz := Finsupp.mem_support_iff.mp h2
      simp_rw [mul_smul_comm] at hnz; rw [repr_sum_apply] at hnz
      obtain ⟨U, hU, hTU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hTU
      obtain ⟨hgU, rfl⟩ := mem_support_contactForm_mul_basis
        (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hTU))
      obtain ⟨hcard, hsum⟩ := ih hU
      rw [Finset.card_insert_of_notMem hgU, Finset.card_insert_of_notMem hg, hcard,
        Finset.sum_insert hgU, Finset.sum_insert hg]
      refine ⟨rfl, ?_⟩
      change g.order + U.sum ContactGen.order = g.order + S.sum ContactGen.order + 1; omega

/-- Full horizontal total derivative $D_j = D_j^{\mathrm{coeff}} + \partial_T^j$ on
`ContactAlgebra m q`. -/
noncomputable def formTotalDeriv {m q : ℕ} (j : Fin m) :
    ContactAlgebra m q →ₗ[ℝ] ContactAlgebra m q :=
  coeffTotalDeriv j + (shiftDeriv j).restrictScalars ℝ
/-- Defining sum formula for `formTotalDeriv`. -/
theorem formTotalDeriv_def {m q : ℕ} (j : Fin m) :
    formTotalDeriv (m := m) (q := q) j =
      coeffTotalDeriv j + (shiftDeriv j).restrictScalars ℝ := by rfl
/-- `formTotalDeriv j` annihilates `1`. -/
@[simp] theorem formTotalDeriv_one {m q : ℕ} (j : Fin m) :
    formTotalDeriv j (1 : ContactAlgebra m q) = 0 := by simp [formTotalDeriv_def]
/-- Leibniz rule for `formTotalDeriv j` under `JetSmoothRing m q` scalar multiplication. -/
theorem formTotalDeriv_smul_ring {m q : ℕ} (j : Fin m) (f : JetSmoothRing m q)
    (ω : ContactAlgebra m q) :
    formTotalDeriv j (f • ω) = totalDerivOp j f • ω + f • formTotalDeriv j ω := by
  simp only [formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply,
    coeffTotalDeriv_smul_ring, (shiftDeriv j).map_smul, smul_add]; abel
/-- Action of `formTotalDeriv j` on a basic contact $1$-form `contactForm α I`. -/
@[simp] theorem formTotalDeriv_contactForm {m q : ℕ} (j : Fin m) (α : Fin q) (I : MultiIndex m) :
    formTotalDeriv j (contactForm (m := m) (q := q) α I) =
      contactForm α (I + Pi.single j 1) := by simp [formTotalDeriv_def]
/-- `formTotalDeriv j` is an $\mathbb{R}$-linear derivation on `ContactAlgebra m q`. -/
theorem formTotalDeriv_mul {m q : ℕ} (j : Fin m) (ω₁ ω₂ : ContactAlgebra m q) :
    formTotalDeriv j (ω₁ * ω₂) = formTotalDeriv j ω₁ * ω₂ + ω₁ * formTotalDeriv j ω₂ := by
  simp only [formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply,
    coeffTotalDeriv_mul, shiftDeriv_mul, add_mul, mul_add]; abel
/-- Schwarz commutativity of horizontal total derivatives. -/
theorem formTotalDeriv_comm {m q : ℕ} (i j : Fin m) (ω : ContactAlgebra m q) :
    formTotalDeriv i (formTotalDeriv j ω) = formTotalDeriv j (formTotalDeriv i ω) := by
  simp only [formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply, map_add]
  rw [coeffTotalDeriv_comm i j ω, shiftDeriv_comm i j ω, coeffTotalDeriv_shiftDeriv_comm i j ω,
    ← coeffTotalDeriv_shiftDeriv_comm j i ω]; abel
/-- `formTotalDeriv j` preserves homogeneous vertical degree. -/
theorem formTotalDeriv_mem_exteriorPower {m q s : ℕ} (j : Fin m) {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    formTotalDeriv j ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) :=
  add_mem (coeffTotalDeriv_mem_exteriorPower j hω) (shiftDeriv_mem_exteriorPower j hω)
/-- Commutator of interior contraction and `formTotalDeriv`. -/
theorem contactContract_formTotalDeriv {m q : ℕ} (α : Fin q) (I : MultiIndex m) (j : Fin m)
    (ω : ContactAlgebra m q) :
    contactContract α I (formTotalDeriv j ω) = formTotalDeriv j (contactContract α I ω) +
      if 0 < I j then contactContract α (I - Pi.single j 1) ω else 0 := by
  simp only [formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply, map_add,
    contactContract_coeffTotalDeriv, contactContract_shiftDeriv]; abel

end TotalAndShiftDerivations

/-! ### 4. Iterated operators and multi-index Leibniz rule -/

section IteratedOperators

private noncomputable def multiEnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (D : Fin m → Module.End R M) (I : MultiIndex m) : Module.End R M :=
  ((List.finRange m).map fun i : Fin m ↦ (D i) ^ (I i)).prod
private theorem multiEnd_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (D : Fin m → Module.End R M) (x : M) : multiEnd D 0 x = x := by
  have h1 : multiEnd D (0 : MultiIndex m) = 1 :=
    List.prod_eq_one fun f hf ↦ by rcases List.mem_map.mp hf with ⟨i, _, rfl⟩; simp
  rw [h1]; rfl
private theorem listProd_multiEnd_add_single {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m : ℕ} (D : Fin m → Module.End R M)
    (hcomm : ∀ i j : Fin m, Commute (D i) (D j)) :
    ∀ (l : List (Fin m)), l.Nodup → ∀ (i : Fin m), i ∈ l → ∀ (I : MultiIndex m),
      (l.map fun j ↦ (D j) ^ ((I + Pi.single i 1 : MultiIndex m) j)).prod =
        D i * (l.map fun j ↦ (D j) ^ (I j)).prod
  | [], _, _, hi, _ => by simp at hi
  | hd :: tl, hnd, i, hi, I => by
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.prod_cons]
    by_cases hihd : i = hd
    · subst hihd
      have htl : (tl.map fun j ↦ (D j) ^ ((I + Pi.single i 1 : MultiIndex m) j)) =
          (tl.map fun j ↦ (D j) ^ (I j)) := List.map_congr_left fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hnd.1 (h ▸ hj)
        rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]
      rw [htl]; simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, pow_succ', mul_assoc]
    · have hhd : (I + Pi.single i 1 : MultiIndex m) hd = I hd := by simp [Ne.symm hihd]
      rw [hhd, listProd_multiEnd_add_single D hcomm tl hnd.2 i
        ((List.mem_cons.mp hi).resolve_left hihd) I, ← mul_assoc,
        ((hcomm i hd).pow_right (I hd)).symm.eq, mul_assoc]
private theorem multiEnd_add_single {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (D : Fin m → Module.End R M) (hcomm : ∀ i j : Fin m, Commute (D i) (D j))
    (I : MultiIndex m) (i : Fin m) (x : M) :
    multiEnd D (I + Pi.single i 1) x = D i (multiEnd D I x) :=
  LinearMap.congr_fun (listProd_multiEnd_add_single D hcomm (List.finRange m)
    (List.nodup_finRange m) i (List.mem_finRange i) I) x
private theorem multiEnd_single {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (D : Fin m → Module.End R M) (hcomm : ∀ i j : Fin m, Commute (D i) (D j))
    (i : Fin m) (x : M) : multiEnd D (Pi.single i 1) x = D i x := by
  rw [← zero_add (Pi.single i 1 : MultiIndex m), multiEnd_add_single D hcomm, multiEnd_zero]
private theorem exists_peel_multiIndex {m n : ℕ} {I : MultiIndex m}
    (hI : MultiIndex.degree I = n + 1) :
    ∃ i : Fin m, I = (I - Pi.single i 1) + Pi.single i 1 ∧
      MultiIndex.degree (I - Pi.single i 1) = n := by
  have hne : I ≠ 0 := fun h ↦ by simp [h] at hI
  rcases (show ∃ i : Fin m, I i ≠ 0 by by_contra h; push Not at h; exact hne (funext h))
    with ⟨i, hi⟩
  have hIeq : I = (I - Pi.single i 1) + Pi.single i 1 := by
    ext k; by_cases hki : k = i <;> [subst hki; simp [hki]]; simp; omega
  have h1 := congrArg MultiIndex.degree hIeq
  rw [MultiIndex.degree_add, MultiIndex.degree_single] at h1; exact ⟨i, hIeq, by omega⟩
private theorem multiEnd_add {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (D : Fin m → Module.End R M) (hcomm : ∀ i j : Fin m, Commute (D i) (D j))
    (I J : MultiIndex m) (x : M) : multiEnd D (I + J) x = multiEnd D I (multiEnd D J x) := by
  have hdeg : ∀ (n : ℕ) (I J : MultiIndex m), MultiIndex.degree I = n →
      multiEnd D (I + J) x = multiEnd D I (multiEnd D J x) := by
    intro n; induction n with
    | zero => intro I J hI; rw [MultiIndex.eq_zero_of_degree_eq_zero hI, zero_add, multiEnd_zero]
    | succ n ih =>
      intro I J hI; rcases exists_peel_multiIndex hI with ⟨i, hIeq, hdeg'⟩
      rw [hIeq, add_right_comm, multiEnd_add_single D hcomm, multiEnd_add_single D hcomm,
        ih _ J hdeg']
  exact hdeg (MultiIndex.degree I) I J rfl
private theorem multiEnd_mem_submodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (D : Fin m → Module.End R M) (hcomm : ∀ i j : Fin m, Commute (D i) (D j))
    {P : Submodule R M} (hP : ∀ i {x}, x ∈ P → D i x ∈ P) (I : MultiIndex m) {x : M}
    (hx : x ∈ P) : multiEnd D I x ∈ P := by
  have hdeg : ∀ (n : ℕ) (I : MultiIndex m), MultiIndex.degree I = n → multiEnd D I x ∈ P := by
    intro n; induction n with
    | zero => intro I hI; rw [MultiIndex.eq_zero_of_degree_eq_zero hI, multiEnd_zero]; exact hx
    | succ n ih =>
      intro I hI; rcases exists_peel_multiIndex hI with ⟨i, hIeq, hdeg'⟩
      rw [hIeq, multiEnd_add_single D hcomm]; exact hP i (ih _ hdeg')
  exact hdeg (MultiIndex.degree I) I rfl
private theorem signedMultiEnd_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module ℝ M] {m : ℕ} (D : Fin m → Module.End R M) (x : M) :
    ((-1 : ℝ) ^ MultiIndex.degree (0 : MultiIndex m)) • multiEnd D 0 x = x := by
  simp [multiEnd_zero]
private theorem signedMultiEnd_add_single {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module ℝ M] [Algebra ℝ R] [IsScalarTower ℝ R M]
    {m : ℕ} (D : Fin m → Module.End R M) (hcomm : ∀ i j : Fin m, Commute (D i) (D j))
    (I : MultiIndex m) (i : Fin m) (x : M) :
    ((-1 : ℝ) ^ MultiIndex.degree (I + Pi.single i 1)) • multiEnd D (I + Pi.single i 1) x =
      -(D i (((-1 : ℝ) ^ MultiIndex.degree I) • multiEnd D I x)) := by
  rw [MultiIndex.degree_add, MultiIndex.degree_single, pow_succ, mul_neg_one, neg_smul,
    multiEnd_add_single D hcomm, LinearMap.map_smul_of_tower]
private theorem signedMultiEnd_add {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module ℝ M] [Algebra ℝ R] [IsScalarTower ℝ R M]
    {m : ℕ} (D : Fin m → Module.End R M) (hcomm : ∀ i j : Fin m, Commute (D i) (D j))
    (I J : MultiIndex m) (x : M) :
    ((-1 : ℝ) ^ MultiIndex.degree (I + J)) • multiEnd D (I + J) x =
      ((-1 : ℝ) ^ MultiIndex.degree I) •
        multiEnd D I (((-1 : ℝ) ^ MultiIndex.degree J) • multiEnd D J x) := by
  rw [MultiIndex.degree_add, pow_add, multiEnd_add D hcomm, LinearMap.map_smul_of_tower,
    smul_smul, mul_comm ((-1 : ℝ) ^ MultiIndex.degree I)]
private theorem formTotalDeriv_end_comm {m q : ℕ} (i j : Fin m) :
    Commute (formTotalDeriv (m := m) (q := q) i) (formTotalDeriv j) :=
  LinearMap.ext fun ω ↦ formTotalDeriv_comm i j ω
private theorem shiftDeriv_end_comm {m q : ℕ} (i j : Fin m) :
    Commute (shiftDeriv (m := m) (q := q) i) (shiftDeriv j) :=
  LinearMap.ext fun ω ↦ shiftDeriv_comm i j ω
/-- Iterated horizontal total derivative $D^I = \prod_{i=1}^m D_i^{I_i}$ on `ContactAlgebra m q`.
-/
noncomputable def iteratedFormTotalDeriv {m q : ℕ} (I : MultiIndex m) :
    ContactAlgebra m q →ₗ[ℝ] ContactAlgebra m q :=
  ((List.finRange m).map fun i : Fin m ↦ (formTotalDeriv (m := m) (q := q) i) ^ (I i)).prod
/-- Defining product formula for `iteratedFormTotalDeriv`. -/
theorem iteratedFormTotalDeriv_def {m q : ℕ} (I : MultiIndex m) :
    iteratedFormTotalDeriv (m := m) (q := q) I =
      ((List.finRange m).map fun i : Fin m ↦ (formTotalDeriv (m := m) (q := q) i) ^ (I i)).prod
        := by rfl
/-- `iteratedFormTotalDeriv 0` is the identity operator. -/
@[simp] theorem iteratedFormTotalDeriv_zero {m q : ℕ} (ω : ContactAlgebra m q) :
    iteratedFormTotalDeriv (0 : MultiIndex m) ω = ω :=
  multiEnd_zero (formTotalDeriv (m := m) (q := q)) ω
/-- Incrementing `I` in coordinate `i` composes `formTotalDeriv i` on the left. -/
theorem iteratedFormTotalDeriv_add_single {m q : ℕ} (I : MultiIndex m) (i : Fin m)
    (ω : ContactAlgebra m q) :
    iteratedFormTotalDeriv (I + Pi.single i 1) ω = formTotalDeriv i (iteratedFormTotalDeriv I ω) :=
  multiEnd_add_single (formTotalDeriv (m := m) (q := q)) formTotalDeriv_end_comm I i ω
/-- `iteratedFormTotalDeriv (Pi.single i 1)` equals `formTotalDeriv i`. -/
@[simp] theorem iteratedFormTotalDeriv_single {m q : ℕ} (i : Fin m) (ω : ContactAlgebra m q) :
    iteratedFormTotalDeriv (Pi.single i 1 : MultiIndex m) ω = formTotalDeriv i ω :=
  multiEnd_single (formTotalDeriv (m := m) (q := q)) formTotalDeriv_end_comm i ω
/-- Additivity of iterated horizontal total derivatives. -/
theorem iteratedFormTotalDeriv_add {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    iteratedFormTotalDeriv (I + J) ω = iteratedFormTotalDeriv I (iteratedFormTotalDeriv J ω) :=
  multiEnd_add (formTotalDeriv (m := m) (q := q)) formTotalDeriv_end_comm I J ω
/-- Commutativity of iterated horizontal total derivatives. -/
theorem iteratedFormTotalDeriv_comm {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    iteratedFormTotalDeriv I (iteratedFormTotalDeriv J ω) =
      iteratedFormTotalDeriv J (iteratedFormTotalDeriv I ω) := by
  rw [← iteratedFormTotalDeriv_add, add_comm, iteratedFormTotalDeriv_add]
/-- `iteratedFormTotalDeriv I` preserves homogeneous vertical degree. -/
theorem iteratedFormTotalDeriv_mem_exteriorPower {m q s : ℕ} (I : MultiIndex m)
    {ω : ContactAlgebra m q} (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    iteratedFormTotalDeriv I ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) :=
  multiEnd_mem_submodule (formTotalDeriv (m := m) (q := q)) formTotalDeriv_end_comm
    (P := (⋀[JetSmoothRing m q]^s (ContactOneForm m q)).restrictScalars ℝ)
    (fun i _ h ↦ formTotalDeriv_mem_exteriorPower i h) I hω
/-- Signed iterated horizontal total derivative $(-1)^{|I|} D^I$ on `ContactAlgebra m q`. -/
noncomputable def signedIteratedFormTotalDeriv {m q : ℕ} (I : MultiIndex m) :
    ContactAlgebra m q →ₗ[ℝ] ContactAlgebra m q :=
  ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedFormTotalDeriv I
/-- Defining formula for `signedIteratedFormTotalDeriv`. -/
theorem signedIteratedFormTotalDeriv_def {m q : ℕ} (I : MultiIndex m) :
    signedIteratedFormTotalDeriv (m := m) (q := q) I =
      ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedFormTotalDeriv I := by rfl
/-- Application formula for `signedIteratedFormTotalDeriv`. -/
theorem signedIteratedFormTotalDeriv_apply {m q : ℕ} (I : MultiIndex m) (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv I ω =
      ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedFormTotalDeriv I ω := by rfl
/-- `signedIteratedFormTotalDeriv 0` is the identity operator. -/
@[simp] theorem signedIteratedFormTotalDeriv_zero {m q : ℕ} (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv (0 : MultiIndex m) ω = ω :=
  signedMultiEnd_zero (formTotalDeriv (m := m) (q := q)) ω
/-- Incrementing `I` in coordinate `i` negates and applies `formTotalDeriv i`. -/
theorem signedIteratedFormTotalDeriv_add_single {m q : ℕ} (I : MultiIndex m) (i : Fin m)
    (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv (I + Pi.single i 1) ω =
      -(formTotalDeriv i (signedIteratedFormTotalDeriv I ω)) :=
  signedMultiEnd_add_single (formTotalDeriv (m := m) (q := q)) formTotalDeriv_end_comm I i ω
/-- `signedIteratedFormTotalDeriv (Pi.single i 1)` equals `-formTotalDeriv i`. -/
@[simp] theorem signedIteratedFormTotalDeriv_single {m q : ℕ} (i : Fin m) (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv (Pi.single i 1 : MultiIndex m) ω = -(formTotalDeriv i ω) := by
  rw [← zero_add (Pi.single i 1 : MultiIndex m), signedIteratedFormTotalDeriv_add_single,
    signedIteratedFormTotalDeriv_zero]
/-- Additivity of signed iterated horizontal total derivatives. -/
theorem signedIteratedFormTotalDeriv_add {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv (I + J) ω =
      signedIteratedFormTotalDeriv I (signedIteratedFormTotalDeriv J ω) :=
  signedMultiEnd_add (formTotalDeriv (m := m) (q := q)) formTotalDeriv_end_comm I J ω
/-- Commutativity of signed iterated horizontal total derivatives. -/
theorem signedIteratedFormTotalDeriv_comm {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv I (signedIteratedFormTotalDeriv J ω) =
      signedIteratedFormTotalDeriv J (signedIteratedFormTotalDeriv I ω) := by
  rw [← signedIteratedFormTotalDeriv_add, add_comm, signedIteratedFormTotalDeriv_add]
/-- `signedIteratedFormTotalDeriv I` preserves homogeneous vertical degree. -/
theorem signedIteratedFormTotalDeriv_mem_exteriorPower {m q s : ℕ} (I : MultiIndex m)
    {ω : ContactAlgebra m q} (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    signedIteratedFormTotalDeriv I ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) :=
  Submodule.smul_mem _ _ (iteratedFormTotalDeriv_mem_exteriorPower I hω)
/-- Iterated shift derivation $\partial_T^I = \prod_{i=1}^m (\partial_T^i)^{I_i}$ on
`ContactAlgebra m q`. -/
noncomputable def iteratedShiftDeriv {m q : ℕ} (I : MultiIndex m) :
    ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
  ((List.finRange m).map fun i : Fin m ↦ (shiftDeriv (m := m) (q := q) i) ^ (I i)).prod
/-- Defining product formula for `iteratedShiftDeriv`. -/
theorem iteratedShiftDeriv_def {m q : ℕ} (I : MultiIndex m) :
    iteratedShiftDeriv (m := m) (q := q) I =
      ((List.finRange m).map fun i : Fin m ↦ (shiftDeriv (m := m) (q := q) i) ^ (I i)).prod := by
  rfl
/-- `iteratedShiftDeriv 0` is the identity operator. -/
@[simp] theorem iteratedShiftDeriv_zero {m q : ℕ} (ω : ContactAlgebra m q) :
    iteratedShiftDeriv (0 : MultiIndex m) ω = ω := multiEnd_zero (shiftDeriv (m := m) (q := q)) ω
/-- Incrementing `I` in coordinate `i` composes `shiftDeriv i` on the left. -/
theorem iteratedShiftDeriv_add_single {m q : ℕ} (I : MultiIndex m) (i : Fin m)
    (ω : ContactAlgebra m q) :
    iteratedShiftDeriv (I + Pi.single i 1) ω = shiftDeriv i (iteratedShiftDeriv I ω) :=
  multiEnd_add_single (shiftDeriv (m := m) (q := q)) shiftDeriv_end_comm I i ω
/-- `iteratedShiftDeriv (Pi.single i 1)` equals `shiftDeriv i`. -/
@[simp] theorem iteratedShiftDeriv_single {m q : ℕ} (i : Fin m) (ω : ContactAlgebra m q) :
    iteratedShiftDeriv (Pi.single i 1 : MultiIndex m) ω = shiftDeriv i ω :=
  multiEnd_single (shiftDeriv (m := m) (q := q)) shiftDeriv_end_comm i ω
/-- Additivity of iterated shift derivations. -/
theorem iteratedShiftDeriv_add {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    iteratedShiftDeriv (I + J) ω = iteratedShiftDeriv I (iteratedShiftDeriv J ω) :=
  multiEnd_add (shiftDeriv (m := m) (q := q)) shiftDeriv_end_comm I J ω
/-- Commutativity of iterated shift derivations. -/
theorem iteratedShiftDeriv_comm {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    iteratedShiftDeriv I (iteratedShiftDeriv J ω) =
      iteratedShiftDeriv J (iteratedShiftDeriv I ω) := by
  rw [← iteratedShiftDeriv_add, add_comm, iteratedShiftDeriv_add]
/-- `iteratedShiftDeriv I` preserves homogeneous vertical degree. -/
theorem iteratedShiftDeriv_mem_exteriorPower {m q s : ℕ} (I : MultiIndex m)
    {ω : ContactAlgebra m q} (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    iteratedShiftDeriv I ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) :=
  multiEnd_mem_submodule (shiftDeriv (m := m) (q := q)) shiftDeriv_end_comm
    (fun i _ h ↦ shiftDeriv_mem_exteriorPower i h) I hω
/-- Action of `iteratedShiftDeriv I` on a basic contact $1$-form `contactForm α J`. -/
@[simp] theorem iteratedShiftDeriv_contactForm {m q : ℕ} (I : MultiIndex m) (α : Fin q)
    (J : MultiIndex m) :
    iteratedShiftDeriv I (contactForm (m := m) (q := q) α J) = contactForm α (J + I) := by
  have hdeg : ∀ (n : ℕ) (I : MultiIndex m), MultiIndex.degree I = n →
      iteratedShiftDeriv I (contactForm (m := m) (q := q) α J) = contactForm α (J + I) := by
    intro n; induction n with
    | zero =>
      intro I hI; rw [MultiIndex.eq_zero_of_degree_eq_zero hI, iteratedShiftDeriv_zero, add_zero]
    | succ n ih =>
      intro I hI; rcases exists_peel_multiIndex hI with ⟨i, hIeq, hdeg'⟩
      conv_lhs => rw [hIeq]
      rw [iteratedShiftDeriv_add_single, ih _ hdeg', shiftDeriv_contactForm, add_assoc, ← hIeq]
  exact hdeg (MultiIndex.degree I) I rfl
/-- Signed iterated shift derivation $(-1)^{|I|} \partial_T^I$ on `ContactAlgebra m q`. -/
noncomputable def signedIteratedShiftDeriv {m q : ℕ} (I : MultiIndex m) :
    ContactAlgebra m q →ₗ[JetSmoothRing m q] ContactAlgebra m q :=
  ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedShiftDeriv I
/-- Defining formula for `signedIteratedShiftDeriv`. -/
theorem signedIteratedShiftDeriv_def {m q : ℕ} (I : MultiIndex m) :
    signedIteratedShiftDeriv (m := m) (q := q) I =
      ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedShiftDeriv I := by rfl
/-- Application formula for `signedIteratedShiftDeriv`. -/
theorem signedIteratedShiftDeriv_apply {m q : ℕ} (I : MultiIndex m) (ω : ContactAlgebra m q) :
    signedIteratedShiftDeriv I ω =
      ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedShiftDeriv I ω := by rfl
/-- `signedIteratedShiftDeriv 0` is the identity operator. -/
@[simp] theorem signedIteratedShiftDeriv_zero {m q : ℕ} (ω : ContactAlgebra m q) :
    signedIteratedShiftDeriv (0 : MultiIndex m) ω = ω :=
  signedMultiEnd_zero (shiftDeriv (m := m) (q := q)) ω
/-- Incrementing `I` in coordinate `i` negates and applies `shiftDeriv i`. -/
theorem signedIteratedShiftDeriv_add_single {m q : ℕ} (I : MultiIndex m) (i : Fin m)
    (ω : ContactAlgebra m q) :
    signedIteratedShiftDeriv (I + Pi.single i 1) ω =
      -(shiftDeriv i (signedIteratedShiftDeriv I ω)) :=
  signedMultiEnd_add_single (shiftDeriv (m := m) (q := q)) shiftDeriv_end_comm I i ω
/-- `signedIteratedShiftDeriv (Pi.single i 1)` equals `-shiftDeriv i`. -/
@[simp] theorem signedIteratedShiftDeriv_single {m q : ℕ} (i : Fin m) (ω : ContactAlgebra m q) :
    signedIteratedShiftDeriv (Pi.single i 1 : MultiIndex m) ω = -(shiftDeriv i ω) := by
  rw [← zero_add (Pi.single i 1 : MultiIndex m), signedIteratedShiftDeriv_add_single,
    signedIteratedShiftDeriv_zero]
/-- Additivity of signed iterated shift derivations. -/
theorem signedIteratedShiftDeriv_add {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    signedIteratedShiftDeriv (I + J) ω =
      signedIteratedShiftDeriv I (signedIteratedShiftDeriv J ω) :=
  signedMultiEnd_add (shiftDeriv (m := m) (q := q)) shiftDeriv_end_comm I J ω
/-- Commutativity of signed iterated shift derivations. -/
theorem signedIteratedShiftDeriv_comm {m q : ℕ} (I J : MultiIndex m) (ω : ContactAlgebra m q) :
    signedIteratedShiftDeriv I (signedIteratedShiftDeriv J ω) =
      signedIteratedShiftDeriv J (signedIteratedShiftDeriv I ω) := by
  rw [← signedIteratedShiftDeriv_add, add_comm, signedIteratedShiftDeriv_add]
/-- `signedIteratedShiftDeriv I` preserves homogeneous vertical degree. -/
theorem signedIteratedShiftDeriv_mem_exteriorPower {m q s : ℕ} (I : MultiIndex m)
    {ω : ContactAlgebra m q} (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    signedIteratedShiftDeriv I ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q) :=
  Submodule.smul_mem _ _ (iteratedShiftDeriv_mem_exteriorPower I hω)
/-- Action of `signedIteratedShiftDeriv I` on a basic contact $1$-form `contactForm α J`. -/
@[simp] theorem signedIteratedShiftDeriv_contactForm {m q : ℕ} (I : MultiIndex m) (α : Fin q)
    (J : MultiIndex m) :
    signedIteratedShiftDeriv I (contactForm (m := m) (q := q) α J) =
      ((-1 : ℝ) ^ MultiIndex.degree I) • contactForm α (J + I) := by
  rw [signedIteratedShiftDeriv_apply, iteratedShiftDeriv_contactForm]
/-- Every basis set `T` appearing in `signedIteratedShiftDeriv I (contactAlgBasis m q S)` has the
same cardinality as `S` and total differential order
`S.sum ContactGen.order + MultiIndex.degree I`. -/
theorem signedIteratedShiftDeriv_basis_support_order {m q : ℕ} (I : MultiIndex m)
    {S T : Finset (ContactGen m q)}
    (hT : T ∈ ((contactAlgBasis m q).repr
      (signedIteratedShiftDeriv I (contactAlgBasis m q S))).support) :
    T.card = S.card ∧ T.sum ContactGen.order = S.sum ContactGen.order + MultiIndex.degree I := by
  have hiter : ∀ (n : ℕ) (I : MultiIndex m), MultiIndex.degree I = n →
      ∀ T ∈ ((contactAlgBasis m q).repr (iteratedShiftDeriv I (contactAlgBasis m q S))).support,
        T.card = S.card ∧ T.sum ContactGen.order = S.sum ContactGen.order + n := by
    intro n; induction n with
    | zero =>
      intro I hI T hT
      rw [MultiIndex.eq_zero_of_degree_eq_zero hI, iteratedShiftDeriv_zero,
        Module.Basis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hT
      subst hT; simp
    | succ n ih =>
      intro I hI T hT; rcases exists_peel_multiIndex hI with ⟨j, hIeq, hdeg'⟩
      rw [hIeq, iteratedShiftDeriv_add_single] at hT
      let ω₀ := iteratedShiftDeriv (I - Pi.single j 1) (contactAlgBasis m q S)
      change T ∈ ((contactAlgBasis m q).repr (shiftDeriv j ω₀)).support at hT
      conv_lhs at hT => rw [← basis_sum_repr ω₀, map_sum]
      have hnz := Finsupp.mem_support_iff.mp hT; rw [repr_sum_apply] at hnz
      obtain ⟨U, hU, hTU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hTU
      obtain ⟨hcardU, hsumU⟩ := ih _ hdeg' U hU
      obtain ⟨hcardT, hsumT⟩ :=
        shiftDeriv_basis_support_order j (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hTU))
      exact ⟨hcardT.trans hcardU, by omega⟩
  rw [signedIteratedShiftDeriv_apply, LinearMapClass.map_smul_of_tower] at hT
  exact hiter (MultiIndex.degree I) I rfl T (Finsupp.support_smul hT)
private theorem choose_succ_eq_add_ite (n k : ℕ) :
    Nat.choose (n + 1) k = Nat.choose n k + if 0 < k then Nat.choose n (k - 1) else 0 := by
  cases k with | zero => simp | succ k => simp [Nat.choose_succ_succ, Nat.add_comm]
private theorem iteratedFormTotalDeriv_smul_step {m q : ℕ} (M : MultiIndex m) (j : Fin m)
    (f : JetSmoothRing m q) (ω : ContactAlgebra m q)
    (ih : iteratedFormTotalDeriv M (f • ω) =
      ∑ K ∈ MultiIndex.iicFinset M, (∏ i : Fin m, Nat.choose (M i) (K i)) •
        (iteratedTotalDeriv K f • iteratedFormTotalDeriv (M - K) ω)) :
    iteratedFormTotalDeriv (M + Pi.single j 1) (f • ω) =
      ∑ K ∈ MultiIndex.iicFinset (M + Pi.single j 1),
        (∏ i : Fin m, Nat.choose ((M + Pi.single j 1 : MultiIndex m) i) (K i)) •
          (iteratedTotalDeriv K f • iteratedFormTotalDeriv ((M + Pi.single j 1) - K) ω) := by
  rw [iteratedFormTotalDeriv_add_single, ih, map_sum]
  simp_rw [map_nsmul, formTotalDeriv_smul_ring, smul_add, Finset.sum_add_distrib]
  let term : MultiIndex m → ContactAlgebra m q := fun K ↦
    iteratedTotalDeriv K f • iteratedFormTotalDeriv ((M + Pi.single j 1) - K) ω
  have hsplit (A K : MultiIndex m) : ∏ i : Fin m, Nat.choose (A i) (K i) =
      (∏ i ∈ Finset.univ.erase j, Nat.choose (A i) (K i)) * Nat.choose (A j) (K j) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ Nat.choose (A i) (K i))
      (Finset.mem_univ j)).symm.trans (mul_comm _ _)
  have her (A K : MultiIndex m) : ∏ i ∈ Finset.univ.erase j,
      Nat.choose ((A + Pi.single j 1 : MultiIndex m) i) (K i) =
      ∏ i ∈ Finset.univ.erase j, Nat.choose (A i) (K i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have hsumA : (∑ K ∈ MultiIndex.iicFinset M, (∏ i : Fin m, Nat.choose (M i) (K i)) •
        (totalDerivOp j (iteratedTotalDeriv K f) • iteratedFormTotalDeriv (M - K) ω)) =
      ∑ K ∈ MultiIndex.iicFinset (M + Pi.single j 1), ((∏ i ∈ Finset.univ.erase j,
        Nat.choose (M i) (K i)) * if 0 < K j then Nat.choose (M j) (K j - 1) else 0) • term K := by
    have hbij : (∑ K ∈ MultiIndex.iicFinset M, (∏ i : Fin m, Nat.choose (M i) (K i)) •
          (totalDerivOp j (iteratedTotalDeriv K f) • iteratedFormTotalDeriv (M - K) ω)) =
        ∑ K ∈ (MultiIndex.iicFinset (M + Pi.single j 1)).filter (fun K ↦ 0 < K j),
          ((∏ i ∈ Finset.univ.erase j, Nat.choose (M i) (K i)) *
            Nat.choose (M j) (K j - 1)) • term K := by
      refine Finset.sum_nbij' (fun K ↦ K + Pi.single j 1) (fun K ↦ K - Pi.single j 1)
        (fun K hK ↦ Finset.mem_filter.mpr ⟨MultiIndex.mem_iicFinset_iff.mpr fun k ↦ by
          have hk := MultiIndex.mem_iicFinset_iff.mp hK k
          by_cases hkj : k = j
          · subst hkj; simpa using Nat.add_le_add_right hk 1
          · simpa [hkj] using hk, by simp⟩)
        (fun K hK ↦ MultiIndex.mem_iicFinset_iff.mpr fun k ↦ by
          have hk := MultiIndex.mem_iicFinset_iff.mp (Finset.mem_filter.mp hK).1 k
          have hKj := (Finset.mem_filter.mp hK).2
          by_cases hkj : k = j
          · subst hkj; simp at hk ⊢; omega
          · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero] at hk ⊢
            exact hk)
        (fun K _ ↦ by ext k; by_cases hkj : k = j <;> simp [hkj])
        (fun K hK ↦ by
          have hKj := (Finset.mem_filter.mp hK).2; ext k
          by_cases hkj : k = j <;> [subst hkj; simp [hkj]]; simp; omega)
        fun K _ ↦ by
          have hsub : (M + Pi.single j 1) - (K + Pi.single j 1) = M - K := by
            ext k; by_cases hkj : k = j <;> simp [hkj]
          have her' : ∏ i ∈ Finset.univ.erase j,
              Nat.choose (M i) ((K + Pi.single j 1 : MultiIndex m) i) =
              ∏ i ∈ Finset.univ.erase j, Nat.choose (M i) (K i) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          dsimp only [term]; rw [hsplit M K, her', hsub, iteratedTotalDeriv_add_single]
          simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, Nat.add_sub_cancel]
    rw [hbij, Finset.sum_filter]; exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> simp
  have hsumB : (∑ K ∈ MultiIndex.iicFinset M, (∏ i : Fin m, Nat.choose (M i) (K i)) •
        (iteratedTotalDeriv K f • formTotalDeriv j (iteratedFormTotalDeriv (M - K) ω))) =
      ∑ K ∈ MultiIndex.iicFinset (M + Pi.single j 1),
        ((∏ i ∈ Finset.univ.erase j, Nat.choose (M i) (K i)) * Nat.choose (M j) (K j)) •
          term K := by
    have hsub_eq : ∀ K ∈ MultiIndex.iicFinset M, (∏ i : Fin m, Nat.choose (M i) (K i)) •
          (iteratedTotalDeriv K f • formTotalDeriv j (iteratedFormTotalDeriv (M - K) ω)) =
        ((∏ i ∈ Finset.univ.erase j, Nat.choose (M i) (K i)) * Nat.choose (M j) (K j)) •
          term K := fun K hK ↦ by
      have hsub : (M + Pi.single j 1) - K = (M - K) + Pi.single j 1 := by
        ext k; by_cases hkj : k = j
        · subst hkj; simpa using Nat.sub_add_comm (MultiIndex.mem_iicFinset_iff.mp hK k)
        · simp [hkj]
      dsimp only [term]; rw [hsplit M K, hsub, iteratedFormTotalDeriv_add_single]
    rw [Finset.sum_congr rfl hsub_eq]
    refine Finset.sum_subset (fun K hK ↦ MultiIndex.mem_iicFinset_iff.mpr
      ((MultiIndex.mem_iicFinset_iff.mp hK).trans (le_add_of_nonneg_right zero_le)))
      fun K hK hnot ↦ ?_
    rw [MultiIndex.mem_iicFinset_iff] at hK hnot
    have hgt : M j < K j := by
      by_contra hle; rw [not_lt] at hle; refine hnot fun k ↦ ?_
      by_cases hkj : k = j <;> [exact hkj ▸ hle; simpa [hkj] using hK k]
    rw [Nat.choose_eq_zero_of_lt hgt, mul_zero, zero_smul]
  rw [hsumA, hsumB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← add_smul, ← mul_add, add_comm (if 0 < K j then Nat.choose (M j) (K j - 1) else 0),
    ← choose_succ_eq_add_ite]; dsimp only [term]; rw [hsplit (M + Pi.single j 1) K, her]
  simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte]
/-- Exact unsigned multi-index Leibniz product rule for `iteratedFormTotalDeriv` on `f • ω`. -/
theorem iteratedFormTotalDeriv_smul_ring {m q : ℕ} (I : MultiIndex m)
    (f : JetSmoothRing m q) (ω : ContactAlgebra m q) :
    iteratedFormTotalDeriv I (f • ω) =
      ∑ K ∈ MultiIndex.iicFinset I, (∏ i : Fin m, Nat.choose (I i) (K i)) •
        (iteratedTotalDeriv K f • iteratedFormTotalDeriv (I - K) ω) := by
  have hmain : ∀ (n : ℕ) (J : MultiIndex m), MultiIndex.degree J = n →
      iteratedFormTotalDeriv J (f • ω) =
        ∑ K ∈ MultiIndex.iicFinset J, (∏ i : Fin m, Nat.choose (J i) (K i)) •
          (iteratedTotalDeriv K f • iteratedFormTotalDeriv (J - K) ω) := by
    intro n; induction n with
    | zero =>
      intro J hJ; rw [MultiIndex.eq_zero_of_degree_eq_zero hJ]
      have h0 : (0 : MultiIndex m) - 0 = 0 := funext fun _ ↦ Nat.sub_self 0
      simp [MultiIndex.iicFinset_zero, h0]
    | succ n ih =>
      intro J hJ; rcases exists_peel_multiIndex hJ with ⟨j, hJeq, hdegM⟩
      rw [hJeq]; exact iteratedFormTotalDeriv_smul_step (J - Pi.single j 1) j f ω (ih _ hdegM)
  exact hmain (MultiIndex.degree I) I rfl
/-- Exact signed multi-index Leibniz product rule for `signedIteratedFormTotalDeriv` on `f • ω`.
-/
theorem signedIteratedFormTotalDeriv_smul_ring {m q : ℕ} (I : MultiIndex m)
    (f : JetSmoothRing m q) (ω : ContactAlgebra m q) :
    signedIteratedFormTotalDeriv I (f • ω) =
      ∑ K ∈ MultiIndex.iicFinset I, (∏ i : Fin m, Nat.choose (I i) (K i)) •
        (signedIteratedTotalDeriv K f • signedIteratedFormTotalDeriv (I - K) ω) := by
  rw [signedIteratedFormTotalDeriv_apply, iteratedFormTotalDeriv_smul_ring, Finset.smul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_; rw [MultiIndex.mem_iicFinset_iff] at hK
  simp only [signedIteratedTotalDeriv_apply, signedIteratedFormTotalDeriv_apply]
  have hdeg : MultiIndex.degree K + MultiIndex.degree (I - K) = MultiIndex.degree I := by
    rw [MultiIndex.degree_sub hK]
    have hle : MultiIndex.degree K ≤ MultiIndex.degree I := Finset.sum_le_sum fun i _ ↦ hK i; omega
  rw [smul_comm ((-1 : ℝ) ^ MultiIndex.degree I)]; congr 1; symm
  rw [smul_assoc, smul_comm (iteratedTotalDeriv K f), smul_smul, ← pow_add, hdeg]
private theorem iteratedFormTotalDeriv_eq_iteratedShiftDeriv_of_coeff_zero {m q : ℕ}
    {ω : ContactAlgebra m q} (hω : ∀ j : Fin m, coeffTotalDeriv j ω = 0) (I : MultiIndex m) :
    iteratedFormTotalDeriv I ω = iteratedShiftDeriv I ω := by
  have hmain : ∀ (n : ℕ) (I : MultiIndex m), MultiIndex.degree I = n →
      iteratedFormTotalDeriv I ω = iteratedShiftDeriv I ω ∧
        ∀ j : Fin m, coeffTotalDeriv j (iteratedShiftDeriv I ω) = 0 := by
    intro n; induction n with
    | zero =>
      intro I hI; rw [MultiIndex.eq_zero_of_degree_eq_zero hI, iteratedFormTotalDeriv_zero,
        iteratedShiftDeriv_zero]; exact ⟨rfl, hω⟩
    | succ n ih =>
      intro I hI; rcases exists_peel_multiIndex hI with ⟨i, hIeq, hdeg'⟩
      obtain ⟨hih, hcoeff⟩ := ih _ hdeg'
      rw [hIeq, iteratedFormTotalDeriv_add_single, iteratedShiftDeriv_add_single, hih]
      exact ⟨by rw [formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply,
        hcoeff i, zero_add], fun j ↦ by rw [coeffTotalDeriv_shiftDeriv_comm, hcoeff j, map_zero]⟩
  exact (hmain (MultiIndex.degree I) I rfl).1
/-- Signed multi-index Leibniz rule for `signedIteratedFormTotalDeriv` on any form `ω`
annihilated by all `coeffTotalDeriv j`. -/
theorem signedIteratedFormTotalDeriv_smul_ring_of_coeffTotalDeriv_eq_zero {m q : ℕ}
    (I : MultiIndex m) (f : JetSmoothRing m q) {ω : ContactAlgebra m q}
    (hω : ∀ j : Fin m, coeffTotalDeriv j ω = 0) :
    signedIteratedFormTotalDeriv I (f • ω) =
      ∑ K ∈ MultiIndex.iicFinset I, (∏ i : Fin m, Nat.choose (I i) (K i)) •
        (signedIteratedTotalDeriv K f • signedIteratedShiftDeriv (I - K) ω) := by
  rw [signedIteratedFormTotalDeriv_smul_ring]; exact Finset.sum_congr rfl fun K _ ↦ by
    rw [signedIteratedFormTotalDeriv_apply, signedIteratedShiftDeriv_apply,
      iteratedFormTotalDeriv_eq_iteratedShiftDeriv_of_coeff_zero hω (I - K)]
/-- Signed multi-index Leibniz rule on basis elements `f • contactAlgBasis m q S`. -/
theorem signedIteratedFormTotalDeriv_smul_basis {m q : ℕ} (I : MultiIndex m)
    (f : JetSmoothRing m q) (S : Finset (ContactGen m q)) :
    signedIteratedFormTotalDeriv I (f • contactAlgBasis m q S) =
      ∑ K ∈ MultiIndex.iicFinset I, (∏ i : Fin m, Nat.choose (I i) (K i)) •
        (signedIteratedTotalDeriv K f •
          signedIteratedShiftDeriv (I - K) (contactAlgBasis m q S)) :=
  signedIteratedFormTotalDeriv_smul_ring_of_coeffTotalDeriv_eq_zero I f
    (fun j ↦ coeffTotalDeriv_basis j S)
/-- Signed multi-index Leibniz rule on basic contact $1$-forms `f • contactForm α J`. -/
theorem signedIteratedFormTotalDeriv_smul_contactForm {m q : ℕ} (I : MultiIndex m)
    (f : JetSmoothRing m q) (α : Fin q) (J : MultiIndex m) :
    signedIteratedFormTotalDeriv I (f • contactForm α J) =
      ∑ K ∈ MultiIndex.iicFinset I, (∏ i : Fin m, Nat.choose (I i) (K i)) •
        (signedIteratedTotalDeriv K f • signedIteratedShiftDeriv (I - K) (contactForm α J)) :=
  signedIteratedFormTotalDeriv_smul_ring_of_coeffTotalDeriv_eq_zero I f
    (fun j ↦ coeffTotalDeriv_contactForm j α J)

end IteratedOperators

/-! ### 5. Vertical exterior derivative `vertDeriv` -/

section VertDeriv

private theorem exists_finset_vertPartial_eq_zero_gen {m q : ℕ} (f : JetSmoothRing m q) :
    ∃ T : Finset (ContactGen m q), ∀ g ∉ T, vertPartial g.fiber g.jet f = 0 := by
  rcases exists_finset_vertPartial_eq_zero f with ⟨S, hS⟩
  exact ⟨S.image fun p ↦ ⟨p.1, p.2⟩, fun g hg ↦
    hS (g.fiber, g.jet) fun hp ↦ hg (Finset.mem_image.mpr ⟨(g.fiber, g.jet), hp, rfl⟩)⟩
private noncomputable def vertDiff {m q : ℕ} (f : JetSmoothRing m q) : ContactAlgebra m q :=
  ∑ g ∈ Classical.choose (exists_finset_vertPartial_eq_zero_gen f),
    vertPartial g.fiber g.jet f • contactForm g.fiber g.jet
private theorem vertDiff_eq_sum_of_support {m q : ℕ} (f : JetSmoothRing m q)
    (T : Finset (ContactGen m q)) (hT : ∀ g ∉ T, vertPartial g.fiber g.jet f = 0) :
    vertDiff f = ∑ g ∈ T, vertPartial g.fiber g.jet f • contactForm g.fiber g.jet := by
  let T₁ := Classical.choose (exists_finset_vertPartial_eq_zero_gen f)
  have hT₁ := Classical.choose_spec (exists_finset_vertPartial_eq_zero_gen f)
  have hsub (U : Finset (ContactGen m q)) (hU : ∀ g ∉ U, vertPartial g.fiber g.jet f = 0)
      (hinc : U ⊆ T₁ ∪ T) :
      ∑ g ∈ U, vertPartial g.fiber g.jet f • contactForm g.fiber g.jet =
        ∑ g ∈ T₁ ∪ T, vertPartial g.fiber g.jet f • contactForm g.fiber g.jet :=
    Finset.sum_subset hinc fun g _ hgU ↦ by rw [hU g hgU, zero_smul]
  exact (hsub T₁ hT₁ Finset.subset_union_left).trans (hsub T hT Finset.subset_union_right).symm
private theorem vertDiff_zero {m q : ℕ} : vertDiff (0 : JetSmoothRing m q) = 0 := by
  rw [vertDiff_eq_sum_of_support 0 ∅ fun g _ ↦ vertPartial_zero g.fiber g.jet]; simp
private theorem vertDiff_add {m q : ℕ} (f₁ f₂ : JetSmoothRing m q) :
    vertDiff (f₁ + f₂) = vertDiff f₁ + vertDiff f₂ := by
  rcases exists_finset_vertPartial_eq_zero_gen f₁ with ⟨T₁, hT₁⟩
  rcases exists_finset_vertPartial_eq_zero_gen f₂ with ⟨T₂, hT₂⟩
  have h1 : ∀ g ∉ T₁ ∪ T₂, vertPartial g.fiber g.jet f₁ = 0 :=
    fun g hg ↦ hT₁ g fun h ↦ hg (Finset.mem_union_left _ h)
  have h2 : ∀ g ∉ T₁ ∪ T₂, vertPartial g.fiber g.jet f₂ = 0 :=
    fun g hg ↦ hT₂ g fun h ↦ hg (Finset.mem_union_right _ h)
  rw [vertDiff_eq_sum_of_support (f₁ + f₂) (T₁ ∪ T₂) fun g hg ↦ by
      rw [vertPartial_add, h1 g hg, h2 g hg, add_zero],
    vertDiff_eq_sum_of_support f₁ (T₁ ∪ T₂) h1, vertDiff_eq_sum_of_support f₂ (T₁ ∪ T₂) h2,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [vertPartial_add, add_smul]
private theorem vertDiff_smul {m q : ℕ} (c : ℝ) (f : JetSmoothRing m q) :
    vertDiff (c • f) = c • vertDiff f := by
  rcases exists_finset_vertPartial_eq_zero_gen f with ⟨T, hT⟩
  rw [vertDiff_eq_sum_of_support (c • f) T fun g hg ↦ by rw [vertPartial_smul, hT g hg, smul_zero],
    vertDiff_eq_sum_of_support f T hT, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [vertPartial_smul, smul_assoc, smul_comm c]
private theorem vertDiff_mul {m q : ℕ} (f₁ f₂ : JetSmoothRing m q) :
    vertDiff (f₁ * f₂) = f₁ • vertDiff f₂ + f₂ • vertDiff f₁ := by
  rcases exists_finset_vertPartial_eq_zero_gen f₁ with ⟨T₁, hT₁⟩
  rcases exists_finset_vertPartial_eq_zero_gen f₂ with ⟨T₂, hT₂⟩
  have h1 : ∀ g ∉ T₁ ∪ T₂, vertPartial g.fiber g.jet f₁ = 0 :=
    fun g hg ↦ hT₁ g fun h ↦ hg (Finset.mem_union_left _ h)
  have h2 : ∀ g ∉ T₁ ∪ T₂, vertPartial g.fiber g.jet f₂ = 0 :=
    fun g hg ↦ hT₂ g fun h ↦ hg (Finset.mem_union_right _ h)
  rw [vertDiff_eq_sum_of_support (f₁ * f₂) (T₁ ∪ T₂) fun g hg ↦ by
      rw [vertPartial_mul, h1 g hg, h2 g hg]; simp,
    vertDiff_eq_sum_of_support f₂ (T₁ ∪ T₂) h2, vertDiff_eq_sum_of_support f₁ (T₁ ∪ T₂) h1,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [vertPartial_mul, add_smul, smul_smul, smul_smul, add_comm, mul_comm (vertPartial _ _ f₁)]
private theorem vertDiff_totalDerivOp {m q : ℕ} (j : Fin m) (f : JetSmoothRing m q) :
    vertDiff (totalDerivOp j f) = formTotalDeriv j (vertDiff f) := by
  rcases exists_finset_vertPartial_eq_zero_gen f with ⟨Tf, hTf⟩
  let T : Finset (ContactGen m q) := Tf ∪ Tf.image (ContactGen.shift j)
  have hback {g : ContactGen m q} (hj : 0 < g.jet j) :
      ContactGen.shift j ⟨g.fiber, g.jet - Pi.single j 1⟩ = g := by
    ext k
    · rfl
    · simp only [ContactGen.shift_jet, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with hkj
      · subst hkj; omega
      · simp
  have hT : ∀ g ∉ T, vertPartial g.fiber g.jet (totalDerivOp j f) = 0 := fun g hg ↦ by
    rw [vertPartial_totalDeriv, hTf g fun h ↦ hg (Finset.mem_union_left _ h),
      totalDerivOp_zero, zero_add]
    split_ifs with hj
    · exact hTf ⟨g.fiber, g.jet - Pi.single j 1⟩ fun hm ↦
        hg (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, hback hj⟩))
    · rfl
  rw [vertDiff_eq_sum_of_support _ T hT, vertDiff_eq_sum_of_support f Tf hTf]
  simp_rw [vertPartial_totalDeriv, add_smul, Finset.sum_add_distrib]
  have hsum1 : (∑ g ∈ T, totalDerivOp j (vertPartial g.fiber g.jet f) • contactForm g.fiber g.jet) =
      coeffTotalDeriv j (∑ g ∈ Tf, vertPartial g.fiber g.jet f • contactForm g.fiber g.jet) := by
    rw [← Finset.sum_subset Finset.subset_union_left fun g _ hg ↦ by
      rw [hTf g hg, totalDerivOp_zero, zero_smul], map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [← contactAlgBasis_singleton, coeffTotalDeriv_smul_basis]
  have hsum2 : (∑ g ∈ T, (if 0 < g.jet j then vertPartial g.fiber (g.jet - Pi.single j 1) f else 0)
        • contactForm g.fiber g.jet) =
      shiftDeriv j (∑ g ∈ Tf, vertPartial g.fiber g.jet f • contactForm g.fiber g.jet) := by
    simp_rw [ite_smul, zero_smul]; rw [← Finset.sum_filter, map_sum]
    simp_rw [map_smul, shiftDeriv_contactForm]
    have hsub : (∑ g ∈ Tf.image (ContactGen.shift j),
          vertPartial g.fiber (g.jet - Pi.single j 1) f • contactForm g.fiber g.jet) =
        ∑ g ∈ T.filter (fun g ↦ 0 < g.jet j),
          vertPartial g.fiber (g.jet - Pi.single j 1) f • contactForm g.fiber g.jet := by
      refine Finset.sum_subset (fun g hg ↦ ?_) fun g hg hnot ↦ ?_
      · rcases Finset.mem_image.mp hg with ⟨g', _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hg, by simp⟩
      · have hm : (⟨g.fiber, g.jet - Pi.single j 1⟩ : ContactGen m q) ∉ Tf := fun hm ↦
          hnot (Finset.mem_image.mpr ⟨_, hm, hback (Finset.mem_filter.mp hg).2⟩)
        rw [hTf _ hm, zero_smul]
    rw [← hsub, Finset.sum_image (fun g₁ _ g₂ _ h ↦ ContactGen.shift_injective j h)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hs : (g.shift j).jet - Pi.single j 1 = g.jet := by
      ext k; by_cases hkj : k = j <;> simp [hkj]
    rw [ContactGen.shift_fiber, hs, ContactGen.shift_jet]
  rw [hsum1, hsum2, formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply]
/-- Vertical exterior derivative $d_V : \Omega^{0,s}(J^\infty) \to \Omega^{0,s+1}(J^\infty)$. -/
noncomputable def vertDeriv {m q : ℕ} : ContactAlgebra m q →ₗ[ℝ] ContactAlgebra m q where
  toFun ω := ((contactAlgBasis m q).repr ω).sum fun S f ↦ vertDiff f * contactAlgBasis m q S
  map_add' ω₁ ω₂ := by
    rw [map_add, Finsupp.sum_add_index]
    · intro S _; rw [vertDiff_zero, zero_mul]
    · intro S _ f₁ f₂; rw [vertDiff_add, add_mul]
  map_smul' c ω := by
    have hrepr : (contactAlgBasis m q).repr (c • ω) = c • (contactAlgBasis m q).repr ω :=
      LinearMapClass.map_smul_of_tower (contactAlgBasis m q).repr c ω
    rw [hrepr, RingHom.id_apply, Finsupp.sum, Finsupp.sum, Finset.smul_sum,
      Finset.sum_subset Finsupp.support_smul fun S _ hS ↦ by
        simp [Finsupp.notMem_support_iff.mp hS, vertDiff_zero]]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finsupp.smul_apply, vertDiff_smul, smul_mul_assoc]
/-- Explicit finite-support expansion of `vertDeriv (f • contactAlgBasis m q S)`. -/
theorem vertDeriv_smul_basis_eq_sum {m q : ℕ} (f : JetSmoothRing m q)
    (S T : Finset (ContactGen m q)) (hT : ∀ g ∉ T, vertPartial g.fiber g.jet f = 0) :
    vertDeriv (f • contactAlgBasis m q S) =
      ∑ g ∈ T, contactForm g.fiber g.jet * (vertPartial g.fiber g.jet f • contactAlgBasis m q S)
        := by
  dsimp only [vertDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.sum_single_index (by rw [vertDiff_zero, zero_mul]),
    vertDiff_eq_sum_of_support f T hT, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_mul_assoc, mul_smul_comm]
/-- `vertDeriv` annihilates every basis element `contactAlgBasis m q S`. -/
@[simp] theorem vertDeriv_basis {m q : ℕ} (S : Finset (ContactGen m q)) :
    vertDeriv (contactAlgBasis m q S) = 0 := by
  simpa using vertDeriv_smul_basis_eq_sum 1 S ∅ fun g _ ↦ vertPartial_one g.fiber g.jet
/-- `vertDeriv` annihilates `1`. -/
@[simp] theorem vertDeriv_one {m q : ℕ} : vertDeriv (1 : ContactAlgebra m q) = 0 := by
  rw [← contactAlgBasis_empty, vertDeriv_basis]
/-- `vertDeriv` annihilates every basic contact $1$-form `contactForm α I`. -/
@[simp] theorem vertDeriv_contactForm {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    vertDeriv (contactForm (m := m) (q := q) α I) = 0 := by
  rw [← contactAlgBasis_singleton, vertDeriv_basis]
/-- `vertDeriv` annihilates real scalars `algebraMap ℝ (ContactAlgebra m q) c`. -/
@[simp] theorem vertDeriv_algebraMap {m q : ℕ} (c : ℝ) :
    vertDeriv (algebraMap ℝ (ContactAlgebra m q) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, vertDeriv_one, smul_zero]
private theorem vertDeriv_smul_ring {m q : ℕ} (f : JetSmoothRing m q) (ω : ContactAlgebra m q) :
    vertDeriv (f • ω) = f • vertDeriv ω + vertDiff f * ω := by
  let supp := ((contactAlgBasis m q).repr ω).support
  have hterm (h : JetSmoothRing m q) (S : Finset (ContactGen m q)) :
      vertDeriv (h • contactAlgBasis m q S) = vertDiff h * contactAlgBasis m q S := by
    rcases exists_finset_vertPartial_eq_zero_gen h with ⟨T, hT⟩
    rw [vertDeriv_smul_basis_eq_sum h S T hT, vertDiff_eq_sum_of_support h T hT, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_mul_assoc, mul_smul_comm]
  have hLHS : vertDeriv (f • ω) =
      ∑ S ∈ supp, vertDiff (f * (contactAlgBasis m q).repr ω S) * contactAlgBasis m q S := by
    conv_lhs => rw [← basis_sum_repr ω, Finset.smul_sum]
    simp_rw [smul_smul, map_sum]; exact Finset.sum_congr rfl fun S _ ↦ hterm _ S
  have hRHS : vertDeriv ω =
      ∑ S ∈ supp, vertDiff ((contactAlgBasis m q).repr ω S) * contactAlgBasis m q S := by
    conv_lhs => rw [← basis_sum_repr ω, map_sum]; exact Finset.sum_congr rfl fun S _ ↦ hterm _ S
  rw [hLHS, hRHS, Finset.smul_sum]; conv_rhs => rhs; rw [← basis_sum_repr ω, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [vertDiff_mul, add_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
/-- `vertDeriv` raises homogeneous vertical degree by `1`, mapping `⋀^s` into `⋀^(s + 1)`. -/
theorem vertDeriv_mem_exteriorPower {m q s : ℕ} {ω : ContactAlgebra m q}
    (hω : ω ∈ ⋀[JetSmoothRing m q]^s (ContactOneForm m q)) :
    vertDeriv ω ∈ ⋀[JetSmoothRing m q]^(s + 1) (ContactOneForm m q) := by
  rw [← basis_sum_repr ω, map_sum]; refine Submodule.sum_mem _ fun S hS ↦ ?_
  have hcard : S.card = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hS) ((mem_exteriorPower_iff_repr_eq_zero ω).mp hω S hne)
  rcases exists_finset_vertPartial_eq_zero_gen ((contactAlgBasis m q).repr ω S) with ⟨T, hT⟩
  rw [vertDeriv_smul_basis_eq_sum _ S T hT]; refine Submodule.sum_mem _ fun g _ ↦ ?_
  rw [contactForm_def, ← hcard]
  exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower _
    (Submodule.smul_mem _ _ (contactAlgBasis_mem_exteriorPower S))
private theorem vertDiff_mul_contactForm {m q : ℕ} (f : JetSmoothRing m q) (α : Fin q)
    (I : MultiIndex m) : vertDiff f * contactForm α I = -(contactForm α I * vertDiff f) := by
  rcases exists_finset_vertPartial_eq_zero_gen f with ⟨T, hT⟩
  rw [vertDiff_eq_sum_of_support f T hT, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, contactForm_mul_comm, smul_neg]
private theorem vertDeriv_contactForm_mul {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (ω : ContactAlgebra m q) : vertDeriv (contactForm α I * ω) =
      -(contactForm α I * vertDeriv ω) := by
  conv_lhs => rw [← basis_sum_repr ω, Finset.mul_sum]
  conv_rhs => rw [← basis_sum_repr ω]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [mul_smul_comm, vertDeriv_smul_ring]
  have hcb : vertDeriv (contactForm α I * contactAlgBasis m q S) = 0 := by
    rw [show contactForm α I = contactForm (⟨α, I⟩ : ContactGen m q).fiber
      (⟨α, I⟩ : ContactGen m q).jet from rfl, contactForm_mul_basis]
    split_ifs <;> [simp; rw [map_zsmul_unit, vertDeriv_basis, smul_zero]]
  rw [hcb, smul_zero, zero_add, vertDeriv_smul_ring, vertDeriv_basis, smul_zero, zero_add,
    ← mul_assoc, vertDiff_mul_contactForm, neg_mul, mul_assoc]
/-- Nilpotency of the vertical exterior derivative: `vertDeriv (vertDeriv ω) = 0`. -/
@[simp] theorem vertDeriv_vertDeriv {m q : ℕ} (ω : ContactAlgebra m q) :
    vertDeriv (vertDeriv ω) = 0 := by
  conv_lhs => rw [← basis_sum_repr ω, map_sum, map_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_; let f := (contactAlgBasis m q).repr ω S
  rcases exists_finset_vertPartial_eq_zero_gen f with ⟨T₀, hT₀⟩
  let U : Finset (ContactGen m q) := T₀ ∪ T₀.biUnion fun g ↦
    Classical.choose (exists_finset_vertPartial_eq_zero_gen (vertPartial g.fiber g.jet f))
  have hU₀ : ∀ g ∉ U, vertPartial g.fiber g.jet f = 0 :=
    fun g hg ↦ hT₀ g fun h ↦ hg (Finset.mem_union_left _ h)
  have hU₁ : ∀ g ∈ U, ∀ g' ∉ U, vertPartial g'.fiber g'.jet (vertPartial g.fiber g.jet f) = 0 := by
    intro g _ g' hg'; by_cases hg0 : g ∈ T₀
    · exact Classical.choose_spec (exists_finset_vertPartial_eq_zero_gen
        (vertPartial g.fiber g.jet f)) g' fun hmem ↦
        hg' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg0, hmem⟩))
    · rw [hT₀ g hg0, vertPartial_zero]
  rw [vertDeriv_smul_basis_eq_sum f S U hU₀, map_sum]
  have hstep : ∀ g ∈ U, vertDeriv (contactForm g.fiber g.jet *
      (vertPartial g.fiber g.jet f • contactAlgBasis m q S)) =
      ∑ g' ∈ U, (vertPartial g'.fiber g'.jet (vertPartial g.fiber g.jet f)) •
        ((contactForm g'.fiber g'.jet * contactForm g.fiber g.jet) * contactAlgBasis m q S) := by
    intro g hg; rw [mul_smul_comm, vertDeriv_smul_ring]
    have h0 : vertDeriv (contactForm g.fiber g.jet * contactAlgBasis m q S) = 0 := by
      rw [vertDeriv_contactForm_mul, vertDeriv_basis, mul_zero, neg_zero]
    rw [h0, smul_zero, zero_add, vertDiff_eq_sum_of_support _ U (hU₁ g hg), Finset.sum_mul]
    exact Finset.sum_congr rfl fun g' _ ↦ by rw [smul_mul_assoc, mul_assoc]
  rw [Finset.sum_congr rfl hstep]
  let A : ContactGen m q → ContactGen m q → ContactAlgebra m q := fun g g' ↦
    (vertPartial g'.fiber g'.jet (vertPartial g.fiber g.jet f)) •
      ((contactForm g'.fiber g'.jet * contactForm g.fiber g.jet) * contactAlgBasis m q S)
  have hneg : (∑ g ∈ U, ∑ g' ∈ U, A g g') = -(∑ g ∈ U, ∑ g' ∈ U, A g g') := calc
    _ = ∑ g' ∈ U, ∑ g ∈ U, A g g' := Finset.sum_comm
    _ = ∑ g ∈ U, ∑ g' ∈ U, -A g g' := Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦
        by dsimp only [A]; rw [vertPartial_comm g.fiber g'.fiber g.jet g'.jet f,
          contactForm_mul_comm g.fiber g'.fiber g.jet g'.jet, neg_mul, smul_neg]
    _ = -(∑ g ∈ U, ∑ g' ∈ U, A g g') := by simp [Finset.sum_neg_distrib]
  have htwo : (2 : ℝ) • (∑ g ∈ U, ∑ g' ∈ U, A g g') = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
  simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) htwo
private theorem vertDeriv_shiftDeriv_basis {m q : ℕ} (j : Fin m) (S : Finset (ContactGen m q)) :
    vertDeriv (shiftDeriv j (contactAlgBasis m q S)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert g S hg ih =>
    rw [contactAlgBasis_insert hg, map_zsmul_unit, shiftDeriv_mul, shiftDeriv_contactForm,
      map_zsmul_unit, map_add, vertDeriv_contactForm_mul, vertDeriv_basis, mul_zero, neg_zero,
      zero_add, vertDeriv_contactForm_mul, ih, mul_zero, neg_zero, smul_zero]
/-- Horizontal-vertical commutativity: `vertDeriv (formTotalDeriv j ω) =
formTotalDeriv j (vertDeriv ω)`. -/
theorem vertDeriv_formTotalDeriv {m q : ℕ} (j : Fin m) (ω : ContactAlgebra m q) :
    vertDeriv (formTotalDeriv j ω) = formTotalDeriv j (vertDeriv ω) := by
  conv_lhs => rw [← basis_sum_repr ω, map_sum, map_sum]
  conv_rhs => rw [← basis_sum_repr ω, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfb : formTotalDeriv j (contactAlgBasis m q S) = shiftDeriv j (contactAlgBasis m q S) := by
    rw [formTotalDeriv_def, LinearMap.add_apply, LinearMap.restrictScalars_apply,
      coeffTotalDeriv_basis, zero_add]
  rw [formTotalDeriv_smul_ring, hfb, map_add, vertDeriv_smul_ring, vertDeriv_basis, smul_zero,
    zero_add, vertDiff_totalDerivOp, vertDeriv_smul_ring, vertDeriv_shiftDeriv_basis, smul_zero,
    zero_add, vertDeriv_smul_ring, vertDeriv_basis, smul_zero, zero_add, formTotalDeriv_mul, hfb]

end VertDeriv

end Manifold
