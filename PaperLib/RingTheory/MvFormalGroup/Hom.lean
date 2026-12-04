module

public import PaperLib.RingTheory.MvFormalGroup.Basic

/-!
# Homomorphisms, Isomorphisms, Coordinate Transport, and Jacobian Criterion

This module develops homomorphisms, isomorphisms, strictness, coordinate transport, integral
descent, and the Jacobian isomorphism criterion for multivariate formal group laws over commutative
rings, building directly on `PaperLib.RingTheory.MvFormalGroup.Basic`.

## Main declarations

- `MvFormalGroupHom`: homomorphisms `f : F → G` between `σ`- and `τ`-dimensional formal group
  laws over `R`, with `jacobian`, `id`, `comp`, `zero`, `map`, `ofMap`, `map_evalPair`,
  `jacobian_id`, and `jacobian_comp`.
- `MvFormalGroupIso`: isomorphisms `e : F ≃ G` of multivariate formal group laws, with `refl`,
  `symm`, `trans`, `IsStrict`, `map`, and `ofMap`.
- `MvFormalGroup.transport`, `MvFormalGroup.transportIso`, `MvFormalGroup.ofMap`:
  coordinate transport `F_f(X, Y) = f⁻¹(f(X) + f(Y))` of `additive σ R` along a formal
  coordinate automorphism `f`, and integral descent of formal group laws along injective ring
  homomorphisms.
- `MvFormalGroupHom.toIso`, `MvFormalGroupHom.isIso_iff_isUnit_det_jacobian`: Jacobian
  determinant criterion for isomorphisms of equal-dimensional formal group laws.
-/

public section

open MvPowerSeries

namespace MvFormalGroup

/-! ### Homomorphisms and isomorphisms of multivariate formal group laws -/

section HomDef

variable {σ τ υ R : Type*} [CommRing R] [DecidableEq σ] [DecidableEq τ]

/-- A **homomorphism** `f : F → G` between `σ`- and `τ`-dimensional formal group laws over `R` is
a constant-free tuple `toSeries : τ → MvPowerSeries σ R` satisfying
`f(F(X, Y)) = G(f(X), f(Y))`. -/
@[ext]
structure MvFormalGroupHom (F : MvFormalGroup σ R) (G : MvFormalGroup τ R) where
  /-- The underlying tuple of formal power series `f_i(X)` indexed by `i : τ`. -/
  toSeries : τ → MvPowerSeries σ R
  /-- Each component `f_i(X)` has zero constant coefficient. -/
  zero_constantCoeff : ∀ i, MvPowerSeries.constantCoeff (toSeries i) = 0
  /-- Compatibility `f(F(X, Y)) = G(f(X), f(Y))` in `MvPowerSeries (σ ⊕ σ) R`. -/
  map_law :
    MvPowerSeries.substComp toSeries F.toSeries =
      G.evalPair
        (fun i ↦ MvPowerSeries.subst (fun j ↦ MvPowerSeries.X (Sum.inl j)) (toSeries i))
        (fun i ↦ MvPowerSeries.subst (fun j ↦ MvPowerSeries.X (Sum.inr j)) (toSeries i))

namespace MvFormalGroupHom

/-- The origin Jacobian matrix `J(f) ∈ M_{τ × σ}(R)` of a formal group homomorphism `f`. -/
noncomputable def jacobian {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (f : MvFormalGroupHom F G) : Matrix τ σ R :=
  MvPowerSeries.originJacobian f.toSeries

/-- Definitional formula for `MvFormalGroupHom.jacobian`. -/
theorem jacobian_def {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (f : MvFormalGroupHom F G) :
    f.jacobian = MvPowerSeries.originJacobian f.toSeries := by rfl

/-- Entrywise evaluation formula for `MvFormalGroupHom.jacobian`. -/
@[simp, grind =] theorem jacobian_apply {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (f : MvFormalGroupHom F G) (i : τ) (j : σ) :
    f.jacobian i j = MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f.toSeries i)) :=
  originJacobian_apply f.toSeries i j

/-- Evaluating a homomorphism `f : F → G` commutes with `evalPair` on constant-free families:
`f(F(a, b)) = G(f(a), f(b))`. -/
@[simp] theorem map_evalPair [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (f : MvFormalGroupHom F G)
    {a b : σ → MvPowerSeries υ R} (ha : ∀ j, constantCoeff (a j) = 0)
    (hb : ∀ j, constantCoeff (b j) = 0) :
    substComp f.toSeries (F.evalPair a b) =
      G.evalPair (substComp f.toSeries a) (substComp f.toSeries b) := by
  have hab : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim a b s) = 0 := by rintro (j | j) <;> simp [ha, hb]
  have hab_s : HasSubst (Sum.elim a b) := hasSubst_of_constantCoeff_zero hab
  let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
  let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
  have hxL₀ : ∀ j, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
  have hxR₀ : ∀ j, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
  have hfL : ∀ i, constantCoeff (subst xL (f.toSeries i)) = 0 := fun i ↦ by
    rw [← substComp_apply, constantCoeff_substComp f.toSeries hxL₀, f.zero_constantCoeff]
  have hfR : ∀ i, constantCoeff (subst xR (f.toSeries i)) = 0 := fun i ↦ by
    rw [← substComp_apply, constantCoeff_substComp f.toSeries hxR₀, f.zero_constantCoeff]
  have hxL_eq : substComp xL (Sum.elim a b) = a := funext fun j ↦ by
    simp [xL, substComp_apply, subst_X hab_s]
  have hxR_eq : substComp xR (Sum.elim a b) = b := funext fun j ↦ by
    simp [xR, substComp_apply, subst_X hab_s]
  have hLaw := congrArg (fun u ↦ substComp u (Sum.elim a b)) f.map_law
  rw [F.evalPair_def, ← substComp_assoc f.toSeries (fun _ ↦ F.zero_constantCoeff _) hab, hLaw,
    G.substComp_evalPair hfL hfR hab]
  congr 1
  · funext i
    have hassoc := congrFun (substComp_assoc f.toSeries hxL₀ hab) i
    rw [hxL_eq] at hassoc; simpa [substComp_apply, xL] using hassoc
  · funext i
    have hassoc := congrFun (substComp_assoc f.toSeries hxR₀ hab) i
    rw [hxR_eq] at hassoc; simpa [substComp_apply, xR] using hassoc

/-- The identity homomorphism `id F : MvFormalGroupHom F F`, given by the coordinate variables `X`.
-/
noncomputable def id [Finite σ] (F : MvFormalGroup σ R) : MvFormalGroupHom F F where
  toSeries := X
  zero_constantCoeff _ := constantCoeff_X _
  map_law := by
    have hL_s : HasSubst (fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) :=
      hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
    have hR_s : HasSubst (fun j : σ ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) :=
      hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
    have hL : (fun i : σ ↦ subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R))
        (X i : MvPowerSeries σ R)) = fun i ↦ X (Sum.inl i) :=
      funext fun i ↦ subst_X hL_s i
    have hR : (fun i : σ ↦ subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))
        (X i : MvPowerSeries σ R)) = fun i ↦ X (Sum.inr i) :=
      funext fun i ↦ subst_X hR_s i
    rw [X_substComp (fun _ ↦ F.zero_constantCoeff _), hL, hR]
    exact F.evalPair_X_inl_X_inr.symm

@[simp, grind =] theorem id_toSeries [Finite σ] (F : MvFormalGroup σ R) :
    (id F).toSeries = X := by rfl

/-- The origin Jacobian matrix of the identity homomorphism `id F` is `1`. -/
@[simp] theorem jacobian_id [Finite σ] (F : MvFormalGroup σ R) : (id F).jacobian = 1 := by
  rw [jacobian_def, id_toSeries, originJacobian_X]

/-- The zero homomorphism `zero F G : MvFormalGroupHom F G`. -/
noncomputable def zero [Finite σ] (F : MvFormalGroup σ R) (G : MvFormalGroup τ R) :
    MvFormalGroupHom F G where
  toSeries := 0
  zero_constantCoeff _ := map_zero _
  map_law := by
    have hF : HasSubst F.toSeries := hasSubst_of_constantCoeff_zero F.zero_constantCoeff
    have hL : HasSubst (fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) :=
      hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
    have hR : HasSubst (fun j : σ ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) :=
      hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
    have hsL : (fun i : τ ↦ subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R))
        ((0 : τ → MvPowerSeries σ R) i)) = 0 := funext fun _ ↦ by
      rw [Pi.zero_apply, ← substAlgHom_apply hL, map_zero, Pi.zero_apply]
    have hsR : (fun i : τ ↦ subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))
        ((0 : τ → MvPowerSeries σ R) i)) = 0 := funext fun _ ↦ by
      rw [Pi.zero_apply, ← substAlgHom_apply hR, map_zero, Pi.zero_apply]
    funext i
    rw [substComp_apply, Pi.zero_apply, ← substAlgHom_apply hF, map_zero, hsL, hsR,
      G.evalPair_zero_zero, Pi.zero_apply]

@[simp, grind =] theorem zero_toSeries [Finite σ] (F : MvFormalGroup σ R)
    (G : MvFormalGroup τ R) : (zero F G).toSeries = 0 := by rfl

@[simp] theorem jacobian_zero [Finite σ] (F : MvFormalGroup σ R) (G : MvFormalGroup τ R) :
    (zero F G).jacobian = 0 := by
  rw [jacobian_def, zero_toSeries, originJacobian_zero]

/-- Composition `g.comp f : MvFormalGroupHom F H` of formal group homomorphisms `f : F → G` and
`g : G → H`. -/
noncomputable def comp [Finite σ] [Finite τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (g : MvFormalGroupHom G H) (f : MvFormalGroupHom F G) : MvFormalGroupHom F H where
  toSeries := substComp g.toSeries f.toSeries
  zero_constantCoeff i := by
    rw [constantCoeff_substComp g.toSeries f.zero_constantCoeff, g.zero_constantCoeff]
  map_law := by
    let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
    let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
    have hXinl : ∀ j : σ, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
    have hXinr : ∀ j : σ, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
    rw [substComp_assoc g.toSeries f.zero_constantCoeff (fun _ ↦ F.zero_constantCoeff _)]
    have hF_eval : F.toSeries = F.evalPair xL xR := F.evalPair_X_inl_X_inr.symm
    conv_lhs => rw [hF_eval]
    rw [f.map_evalPair hXinl hXinr,
      g.map_evalPair (fun _ ↦ by rw [constantCoeff_substComp _ hXinl, f.zero_constantCoeff])
        (fun _ ↦ by rw [constantCoeff_substComp _ hXinr, f.zero_constantCoeff])]
    congr 1
    · funext i
      simpa [substComp_apply, xL] using
        congrFun (substComp_assoc g.toSeries f.zero_constantCoeff hXinl) i |>.symm
    · funext i
      simpa [substComp_apply, xR] using
        congrFun (substComp_assoc g.toSeries f.zero_constantCoeff hXinr) i |>.symm

@[simp, grind =] theorem comp_toSeries [Finite σ] [Finite τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (g : MvFormalGroupHom G H) (f : MvFormalGroupHom F G) :
    (g.comp f).toSeries = substComp g.toSeries f.toSeries := by rfl

/-- The origin Jacobian matrix of a composite homomorphism is the matrix product of Jacobians:
`J(g ∘ f) = J(g) * J(f)`. -/
@[simp] theorem jacobian_comp [Finite σ] [Fintype τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (g : MvFormalGroupHom G H) (f : MvFormalGroupHom F G) :
    (g.comp f).jacobian = g.jacobian * f.jacobian := by
  rw [jacobian_def, comp_toSeries, originJacobian_substComp g.toSeries f.zero_constantCoeff,
    jacobian_def, jacobian_def]

@[simp] theorem id_comp [Finite σ] [Finite τ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} (f : MvFormalGroupHom F G) :
    (id G).comp f = f := by
  ext i d; rw [comp_toSeries, id_toSeries, X_substComp f.zero_constantCoeff]

@[simp] theorem comp_id [Finite σ] [Finite τ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} (f : MvFormalGroupHom F G) :
    f.comp (id F) = f := by
  ext i d; rw [comp_toSeries, id_toSeries, substComp_X_right]

theorem comp_assoc {ω : Type*} [Finite σ] [Finite τ] [Finite υ] [Finite ω] [DecidableEq υ]
    [DecidableEq ω] {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    {K : MvFormalGroup ω R} (h : MvFormalGroupHom H K) (g : MvFormalGroupHom G H)
    (f : MvFormalGroupHom F G) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext i d
  rw [comp_toSeries, comp_toSeries, comp_toSeries, comp_toSeries,
    substComp_assoc h.toSeries g.zero_constantCoeff f.zero_constantCoeff]

/-- Every homomorphism of formal group laws intertwines formal inverses:
`f ∘_subst i_F = i_G ∘_subst f`. -/
theorem substComp_invSeries [Fintype σ] [Fintype τ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} (f : MvFormalGroupHom F G) :
    substComp f.toSeries F.invSeries = substComp G.invSeries f.toSeries := by
  have hX₀ : ∀ j : σ, constantCoeff (X j : MvPowerSeries σ R) = 0 := fun _ ↦ constantCoeff_X _
  have hfx₀ : ∀ i : τ, constantCoeff (substComp f.toSeries F.invSeries i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp f.toSeries F.constantCoeff_invSeries, f.zero_constantCoeff]
  have hgf₀ : ∀ i : τ, constantCoeff (substComp G.invSeries f.toSeries i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp G.invSeries f.zero_constantCoeff, G.constantCoeff_invSeries]
  have hcancel : G.evalPair f.toSeries (substComp f.toSeries F.invSeries) = 0 := by
    have hfx : substComp f.toSeries (X : σ → MvPowerSeries σ R) = f.toSeries :=
      substComp_X_right _
    have hme := f.map_evalPair hX₀ F.constantCoeff_invSeries
    rw [hfx, F.evalPair_invSeries_right] at hme
    rw [← hme]
    funext i
    rw [substComp_apply, Pi.zero_apply,
      subst_zero_of_constantCoeff_zero (f.zero_constantCoeff i)]
  calc
    substComp f.toSeries F.invSeries =
        G.evalPair 0 (substComp f.toSeries F.invSeries) := (G.evalPair_zero_left' hfx₀).symm
    _ = G.evalPair (G.evalPair (substComp G.invSeries f.toSeries) f.toSeries)
          (substComp f.toSeries F.invSeries) := by
      rw [G.evalPair_invSeries_left' f.zero_constantCoeff]
    _ = G.evalPair (substComp G.invSeries f.toSeries)
          (G.evalPair f.toSeries (substComp f.toSeries F.invSeries)) :=
      G.evalPair_assoc hgf₀ f.zero_constantCoeff hfx₀
    _ = G.evalPair (substComp G.invSeries f.toSeries) 0 := by rw [hcancel]
    _ = substComp G.invSeries f.toSeries := G.evalPair_zero_right' hgf₀

section BaseChange

variable {S : Type*} [CommRing S]

/-- Base change `f.map φ : MvFormalGroupHom (F.map φ) (G.map φ)` of a formal group homomorphism
`f` along a ring homomorphism `φ : R →+* S`. -/
noncomputable def map [Finite σ] [Finite τ] {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (φ : R →+* S) (f : MvFormalGroupHom F G) : MvFormalGroupHom (F.map φ) (G.map φ) where
  toSeries i := MvPowerSeries.map φ (f.toSeries i)
  zero_constantCoeff i := by rw [constantCoeff_map, f.zero_constantCoeff, map_zero]
  map_law := by
    have hF₀ : HasSubst F.toSeries := hasSubst_of_constantCoeff_zero F.zero_constantCoeff
    have hfL : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R))
        (f.toSeries i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp f.toSeries (fun _ ↦ constantCoeff_X _),
        f.zero_constantCoeff]
    have hfR : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))
        (f.toSeries i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp f.toSeries (fun _ ↦ constantCoeff_X _),
        f.zero_constantCoeff]
    funext i
    have hi := congrArg (MvPowerSeries.map φ) (congrFun f.map_law i)
    rw [substComp_apply, map_subst hF₀] at hi
    rw [G.map_evalPair φ hfL hfR i] at hi
    rw [substComp_apply]
    have hmapF : (F.map φ).toSeries = fun s ↦ MvPowerSeries.map φ (F.toSeries s) :=
      funext fun s ↦ F.map_toSeries φ s
    rw [hmapF, hi]
    congr 1
    · funext k
      rw [map_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _))]
      congr 1; funext j; simp [map_X]
    · funext k
      rw [map_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _))]
      congr 1; funext j; simp [map_X]

@[simp, grind =] theorem map_toSeries [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (φ : R →+* S) (f : MvFormalGroupHom F G) (i : τ) :
    (f.map φ).toSeries i = MvPowerSeries.map φ (f.toSeries i) := by rfl

/-- The Jacobian matrix of a base-changed homomorphism satisfies `J(φ_* f) = φ(J(f))`. -/
@[simp] theorem jacobian_map [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (φ : R →+* S) (f : MvFormalGroupHom F G) :
    (f.map φ).jacobian = f.jacobian.map φ := by
  ext i j
  rw [jacobian_def, originJacobian_eq_coeff_single, map_toSeries, coeff_map, Matrix.map_apply,
    jacobian_def, originJacobian_eq_coeff_single]

@[simp] theorem map_id [Finite σ] (φ : R →+* S) (F : MvFormalGroup σ R) :
    (id F).map φ = id (F.map φ) := by
  ext i d; simp [map_X]

@[simp] theorem map_comp [Finite σ] [Finite τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (φ : R →+* S) (g : MvFormalGroupHom G H) (f : MvFormalGroupHom F G) :
    (g.comp f).map φ = (g.map φ).comp (f.map φ) := by
  ext i d
  rw [map_toSeries, comp_toSeries, substComp_apply,
    map_subst (hasSubst_of_constantCoeff_zero f.zero_constantCoeff), comp_toSeries, substComp_apply]
  rfl

/-- Descent of a formal group homomorphism along an injective ring homomorphism `φ : R ↪ S`. -/
noncomputable def ofMap [Finite σ] [Finite τ] (φ : R →+* S) (hφ : Function.Injective φ)
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (g : MvFormalGroupHom (F.map φ) (G.map φ)) (f : τ → MvPowerSeries σ R)
    (hf : ∀ i, MvPowerSeries.map φ (f i) = g.toSeries i) : MvFormalGroupHom F G where
  toSeries := f
  zero_constantCoeff i := hφ (by rw [← constantCoeff_map, hf i, g.zero_constantCoeff, map_zero])
  map_law := by
    have hf₀ : ∀ i, constantCoeff (f i) = 0 := fun i ↦
      hφ (by rw [← constantCoeff_map, hf i, g.zero_constantCoeff, map_zero])
    have hF₀ : HasSubst F.toSeries := hasSubst_of_constantCoeff_zero F.zero_constantCoeff
    have hfL : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R))
        (f i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    have hfR : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))
        (f i)) = 0 := fun i ↦ by
      rw [← substComp_apply, constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    funext i; ext d; apply hφ
    rw [← coeff_map, ← coeff_map, substComp_apply, map_subst hF₀, G.map_evalPair φ hfL hfR i]
    have hglaw := congrArg (coeff d) (congrFun g.map_law i)
    rw [substComp_apply] at hglaw
    have hmapF : (fun s ↦ MvPowerSeries.map φ (F.toSeries s)) = (F.map φ).toSeries :=
      funext fun s ↦ (F.map_toSeries φ s).symm
    have hmapL : (fun k : τ ↦ MvPowerSeries.map φ
        (subst (fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) (f k))) =
        fun k ↦ subst (fun j : σ ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) S)) (g.toSeries k) :=
      funext fun k ↦ by
        rw [map_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)), hf k]
        congr 1; funext j; simp [map_X]
    have hmapR : (fun k : τ ↦ MvPowerSeries.map φ
        (subst (fun j : σ ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) (f k))) =
        fun k ↦ subst (fun j : σ ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) S)) (g.toSeries k) :=
      funext fun k ↦ by
        rw [map_subst (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)), hf k]
        congr 1; funext j; simp [map_X]
    rw [hf i, hmapF, hmapL, hmapR]
    exact hglaw

end BaseChange

end MvFormalGroupHom

/-! ### Formal group isomorphisms and strictness -/

/-- An **isomorphism** `e : F ≃ G` between `σ`- and `τ`-dimensional formal group laws over `R`,
consisting of mutually inverse homomorphisms `toHom : MvFormalGroupHom F G` and
`invHom : MvFormalGroupHom G F`. -/
@[ext]
structure MvFormalGroupIso [Finite σ] [Finite τ]
    (F : MvFormalGroup σ R) (G : MvFormalGroup τ R) where
  /-- The forward homomorphism. -/
  toHom : MvFormalGroupHom F G
  /-- The inverse homomorphism. -/
  invHom : MvFormalGroupHom G F
  /-- Right inverse identity `toHom ∘ invHom = id G`. -/
  comp_inv : toHom.comp invHom = MvFormalGroupHom.id G
  /-- Left inverse identity `invHom ∘ toHom = id F`. -/
  inv_comp : invHom.comp toHom = MvFormalGroupHom.id F

namespace MvFormalGroupIso

/-- A formal group isomorphism `e : F ≃ G` in dimension `σ` is **strict** if its origin Jacobian
matrix is the identity matrix `1`. -/
def IsStrict [Finite σ] {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G) : Prop :=
  e.toHom.jacobian = 1

/-- Definitional formula for `MvFormalGroupIso.IsStrict`. -/
theorem isStrict_def [Finite σ] {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G) :
    e.IsStrict = (e.toHom.jacobian = 1) := by rfl

/-- Characterization of `MvFormalGroupIso.IsStrict` as `e.toHom.jacobian = 1`. -/
@[simp, grind =] theorem isStrict_iff [Finite σ] {F G : MvFormalGroup σ R}
    (e : MvFormalGroupIso F G) : e.IsStrict ↔ e.toHom.jacobian = 1 := Iff.rfl

/-- The identity isomorphism `refl F : MvFormalGroupIso F F`. -/
noncomputable def refl [Finite σ] (F : MvFormalGroup σ R) : MvFormalGroupIso F F where
  toHom := MvFormalGroupHom.id F
  invHom := MvFormalGroupHom.id F
  comp_inv := MvFormalGroupHom.id_comp _
  inv_comp := MvFormalGroupHom.id_comp _

@[simp] theorem refl_toHom [Finite σ] (F : MvFormalGroup σ R) :
    (refl F).toHom = MvFormalGroupHom.id F := by rfl

@[simp] theorem refl_invHom [Finite σ] (F : MvFormalGroup σ R) :
    (refl F).invHom = MvFormalGroupHom.id F := by rfl

theorem isStrict_refl [Finite σ] (F : MvFormalGroup σ R) : (refl F).IsStrict := by
  simp [isStrict_iff]

/-- Symmetry of formal group isomorphisms. -/
def symm [Finite σ] [Finite τ] {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (e : MvFormalGroupIso F G) : MvFormalGroupIso G F where
  toHom := e.invHom
  invHom := e.toHom
  comp_inv := e.inv_comp
  inv_comp := e.comp_inv

@[simp] theorem symm_toHom [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (e : MvFormalGroupIso F G) : e.symm.toHom = e.invHom := by rfl

@[simp] theorem symm_invHom [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (e : MvFormalGroupIso F G) : e.symm.invHom = e.toHom := by rfl

@[simp] theorem symm_symm [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (e : MvFormalGroupIso F G) : e.symm.symm = e := by
  cases e; rfl

/-- Transitivity of formal group isomorphisms (`e₁.trans e₂` applies `e₁` then `e₂`). -/
noncomputable def trans [Finite σ] [Finite τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (e₁ : MvFormalGroupIso F G) (e₂ : MvFormalGroupIso G H) : MvFormalGroupIso F H where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  comp_inv := by
    rw [MvFormalGroupHom.comp_assoc, ← MvFormalGroupHom.comp_assoc e₁.toHom, e₁.comp_inv,
      MvFormalGroupHom.id_comp, e₂.comp_inv]
  inv_comp := by
    rw [MvFormalGroupHom.comp_assoc, ← MvFormalGroupHom.comp_assoc e₂.invHom, e₂.inv_comp,
      MvFormalGroupHom.id_comp, e₁.inv_comp]

@[simp] theorem trans_toHom [Finite σ] [Finite τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (e₁ : MvFormalGroupIso F G) (e₂ : MvFormalGroupIso G H) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

@[simp] theorem trans_invHom [Finite σ] [Finite τ] [Finite υ] [DecidableEq υ]
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R} {H : MvFormalGroup υ R}
    (e₁ : MvFormalGroupIso F G) (e₂ : MvFormalGroupIso G H) :
    (e₁.trans e₂).invHom = e₁.invHom.comp e₂.invHom := by rfl

theorem isStrict_symm [Finite σ] {F G : MvFormalGroup σ R} (e : MvFormalGroupIso F G)
    (he : e.IsStrict) : e.symm.IsStrict := by
  cases nonempty_fintype σ
  rw [isStrict_iff, symm_toHom]
  have hmul : e.invHom.jacobian * e.toHom.jacobian = 1 := by
    rw [← MvFormalGroupHom.jacobian_comp, e.inv_comp, MvFormalGroupHom.jacobian_id]
  rwa [e.isStrict_iff.mp he, Matrix.mul_one] at hmul

theorem isStrict_trans [Finite σ] {F G H : MvFormalGroup σ R}
    (e₁ : MvFormalGroupIso F G) (e₂ : MvFormalGroupIso G H)
    (h₁ : e₁.IsStrict) (h₂ : e₂.IsStrict) : (e₁.trans e₂).IsStrict := by
  cases nonempty_fintype σ
  rw [isStrict_iff, trans_toHom, MvFormalGroupHom.jacobian_comp,
    e₁.isStrict_iff.mp h₁, e₂.isStrict_iff.mp h₂, one_mul]

section BaseChange

variable {S : Type*} [CommRing S]

/-- Base change `e.map φ : MvFormalGroupIso (F.map φ) (G.map φ)` of a formal group isomorphism
`e` along a ring homomorphism `φ : R →+* S`. -/
noncomputable def map [Finite σ] [Finite τ] {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (φ : R →+* S) (e : MvFormalGroupIso F G) : MvFormalGroupIso (F.map φ) (G.map φ) where
  toHom := e.toHom.map φ
  invHom := e.invHom.map φ
  comp_inv := by rw [← MvFormalGroupHom.map_comp, e.comp_inv, MvFormalGroupHom.map_id]
  inv_comp := by rw [← MvFormalGroupHom.map_comp, e.inv_comp, MvFormalGroupHom.map_id]

@[simp] theorem map_toHom [Finite σ] [Finite τ] {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (φ : R →+* S) (e : MvFormalGroupIso F G) : (e.map φ).toHom = e.toHom.map φ := by rfl

@[simp] theorem map_invHom [Finite σ] [Finite τ] {F : MvFormalGroup σ R}
    {G : MvFormalGroup τ R} (φ : R →+* S) (e : MvFormalGroupIso F G) :
    (e.map φ).invHom = e.invHom.map φ := by rfl

theorem isStrict_map [Finite σ] {F G : MvFormalGroup σ R} (φ : R →+* S)
    (e : MvFormalGroupIso F G) (he : e.IsStrict) : (e.map φ).IsStrict := by
  rw [isStrict_iff, map_toHom, MvFormalGroupHom.jacobian_map, e.isStrict_iff.mp he]
  ext i j; simp [Matrix.one_apply]

/-- Descent of a formal group isomorphism along an injective ring homomorphism `φ : R ↪ S`. -/
noncomputable def ofMap [Finite σ] [Finite τ] (φ : R →+* S) (hφ : Function.Injective φ)
    {F : MvFormalGroup σ R} {G : MvFormalGroup τ R}
    (e : MvFormalGroupIso (F.map φ) (G.map φ))
    (f : τ → MvPowerSeries σ R) (g : σ → MvPowerSeries τ R)
    (hf : ∀ i, MvPowerSeries.map φ (f i) = e.toHom.toSeries i)
    (hg : ∀ i, MvPowerSeries.map φ (g i) = e.invHom.toSeries i) :
    MvFormalGroupIso F G where
  toHom := MvFormalGroupHom.ofMap φ hφ e.toHom f hf
  invHom := MvFormalGroupHom.ofMap φ hφ e.invHom g hg
  comp_inv := by
    have hg₀ : ∀ j, constantCoeff (g j) = 0 :=
      (MvFormalGroupHom.ofMap φ hφ e.invHom g hg).zero_constantCoeff
    ext i d; apply hφ
    have h1 := congrArg (coeff d) (congrFun (congrArg MvFormalGroupHom.toSeries e.comp_inv) i)
    rw [MvFormalGroupHom.comp_toSeries, substComp_apply, MvFormalGroupHom.id_toSeries] at h1
    rw [← coeff_map, ← coeff_map, MvFormalGroupHom.comp_toSeries, substComp_apply]
    change (coeff d) ((MvPowerSeries.map φ) (subst g (f i))) =
      (coeff d) ((MvPowerSeries.map φ) ((MvFormalGroupHom.id G).toSeries i))
    rw [map_subst (hasSubst_of_constantCoeff_zero hg₀), MvFormalGroupHom.id_toSeries, map_X]
    simpa [hf, hg] using h1
  inv_comp := by
    have hf₀ : ∀ j, constantCoeff (f j) = 0 :=
      (MvFormalGroupHom.ofMap φ hφ e.toHom f hf).zero_constantCoeff
    ext i d; apply hφ
    have h1 := congrArg (coeff d) (congrFun (congrArg MvFormalGroupHom.toSeries e.inv_comp) i)
    rw [MvFormalGroupHom.comp_toSeries, substComp_apply, MvFormalGroupHom.id_toSeries] at h1
    rw [← coeff_map, ← coeff_map, MvFormalGroupHom.comp_toSeries, substComp_apply]
    change (coeff d) ((MvPowerSeries.map φ) (subst f (g i))) =
      (coeff d) ((MvPowerSeries.map φ) ((MvFormalGroupHom.id F).toSeries i))
    rw [map_subst (hasSubst_of_constantCoeff_zero hf₀), MvFormalGroupHom.id_toSeries, map_X]
    simpa [hf, hg] using h1

end BaseChange

end MvFormalGroupIso

end HomDef

/-! ### Coordinate transport and integral descent of formal group laws -/

section TransportAndDescent

variable {σ R S : Type*} [CommRing R] [CommRing S]

private lemma originJacobian_subst_X_inl [Finite σ] (f : σ → MvPowerSeries σ R) :
    originJacobian (substComp f (fun r : σ ↦ (X (Sum.inl r) : MvPowerSeries (σ ⊕ σ) R))) =
      Matrix.of fun a s ↦ Sum.elim (fun b ↦ originJacobian f a b) (fun _ ↦ 0) s := by
  classical
  cases nonempty_fintype σ
  have hL : originJacobian (fun r : σ ↦ (X (Sum.inl r) : MvPowerSeries (σ ⊕ σ) R)) =
      Matrix.of fun r s ↦ Sum.elim (fun b ↦ if r = b then (1 : R) else 0) (fun _ ↦ 0) s := by
    ext r (b | b)
    · simp only [originJacobian_eq_coeff_single, coeff_X, Matrix.of_apply, Sum.elim_inl]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (Sum.inl_injective ((Finsupp.single_left_inj
          (one_ne_zero (α := ℕ))).mp h1)).symm
      · exfalso; exact h1 (by subst h2; rfl)
      · rfl
    · simp only [originJacobian_eq_coeff_single, coeff_X, Matrix.of_apply, Sum.elim_inr]
      rw [ite_eq_right]
      intro h; exact Sum.inr_ne_inl ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
  rw [originJacobian_substComp f (fun _ ↦ constantCoeff_X _), hL]
  ext a (b | b) <;> simp [Matrix.mul_apply]

private lemma originJacobian_subst_X_inr [Finite σ] (f : σ → MvPowerSeries σ R) :
    originJacobian (substComp f (fun r : σ ↦ (X (Sum.inr r) : MvPowerSeries (σ ⊕ σ) R))) =
      Matrix.of fun a s ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ originJacobian f a b) s := by
  classical
  cases nonempty_fintype σ
  have hR : originJacobian (fun r : σ ↦ (X (Sum.inr r) : MvPowerSeries (σ ⊕ σ) R)) =
      Matrix.of fun r s ↦ Sum.elim (fun _ ↦ 0) (fun b ↦ if r = b then (1 : R) else 0) s := by
    ext r (b | b)
    · simp only [originJacobian_eq_coeff_single, coeff_X, Matrix.of_apply, Sum.elim_inl]
      rw [ite_eq_right]
      intro h; exact Sum.inl_ne_inr ((Finsupp.single_left_inj (one_ne_zero (α := ℕ))).mp h)
    · simp only [originJacobian_eq_coeff_single, coeff_X, Matrix.of_apply, Sum.elim_inr]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (Sum.inr_injective ((Finsupp.single_left_inj
          (one_ne_zero (α := ℕ))).mp h1)).symm
      · exfalso; exact h1 (by subst h2; rfl)
      · rfl
  rw [originJacobian_substComp f (fun _ ↦ constantCoeff_X _), hR]
  ext a (b | b) <;> simp [Matrix.mul_apply]

section
variable [DecidableEq σ]

/-- **Coordinate transport** of the additive formal group law along a formal coordinate
automorphism `f : σ → MvPowerSeries σ R`, defined by `F_f(X, Y) = f⁻¹(f(X) + f(Y))`. -/
noncomputable def transport [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    MvFormalGroup σ R where
  toSeries := substComp (formalCoordInv f)
    (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
      substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)))
  zero_constantCoeff i := by
    have hL : ∀ k, constantCoeff (substComp f
        (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) k) = 0 := fun k ↦ by
      rw [constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    have hR : ∀ k, constantCoeff (substComp f
        (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) k) = 0 := fun k ↦ by
      rw [constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    rw [constantCoeff_substComp _ (fun k ↦ by rw [Pi.add_apply, map_add, hL k, hR k, add_zero]),
      constantCoeff_formalCoordInv hf₀ hdet]
  lin_coeff_left i j := by
    let fL := substComp f (fun r : σ ↦ (X (Sum.inl r) : MvPowerSeries (σ ⊕ σ) R))
    let fR := substComp f (fun r : σ ↦ (X (Sum.inr r) : MvPowerSeries (σ ⊕ σ) R))
    have hfL₀ : ∀ k, constantCoeff (fL k) = 0 := fun k ↦ by
      rw [constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    have hfR₀ : ∀ k, constantCoeff (fR k) = 0 := fun k ↦ by
      rw [constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    have hJ : originJacobian (substComp (formalCoordInv f) (fL + fR)) =
        originJacobian (formalCoordInv f) * (originJacobian fL + originJacobian fR) := by
      rw [originJacobian_substComp _ (fun k ↦ by rw [Pi.add_apply, map_add, hfL₀, hfR₀, add_zero])]
      congr 1; ext a b
      simp only [originJacobian_eq_coeff_single, Pi.add_apply, map_add, Matrix.add_apply]
    rw [← originJacobian_eq_coeff_single]
    change originJacobian (substComp (formalCoordInv f) (fL + fR)) i (Sum.inl j) = _
    rw [hJ, Matrix.mul_apply, originJacobian_formalCoordInv hf₀ hdet]
    have hmul := congrArg (fun M : Matrix σ σ R ↦ M i j)
      (Matrix.nonsing_inv_mul (originJacobian f) hdet)
    simpa [fL, fR, originJacobian_subst_X_inl, originJacobian_subst_X_inr, Matrix.mul_apply,
      Matrix.one_apply] using hmul
  lin_coeff_right i j := by
    let fL := substComp f (fun r : σ ↦ (X (Sum.inl r) : MvPowerSeries (σ ⊕ σ) R))
    let fR := substComp f (fun r : σ ↦ (X (Sum.inr r) : MvPowerSeries (σ ⊕ σ) R))
    have hfL₀ : ∀ k, constantCoeff (fL k) = 0 := fun k ↦ by
      rw [constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    have hfR₀ : ∀ k, constantCoeff (fR k) = 0 := fun k ↦ by
      rw [constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀]
    have hJ : originJacobian (substComp (formalCoordInv f) (fL + fR)) =
        originJacobian (formalCoordInv f) * (originJacobian fL + originJacobian fR) := by
      rw [originJacobian_substComp _ (fun k ↦ by rw [Pi.add_apply, map_add, hfL₀, hfR₀, add_zero])]
      congr 1; ext a b
      simp only [originJacobian_eq_coeff_single, Pi.add_apply, map_add, Matrix.add_apply]
    rw [← originJacobian_eq_coeff_single]
    change originJacobian (substComp (formalCoordInv f) (fL + fR)) i (Sum.inr j) = _
    rw [hJ, Matrix.mul_apply, originJacobian_formalCoordInv hf₀ hdet]
    have hmul := congrArg (fun M : Matrix σ σ R ↦ M i j)
      (Matrix.nonsing_inv_mul (originJacobian f) hdet)
    simpa [fL, fR, originJacobian_subst_X_inl, originJacobian_subst_X_inr, Matrix.mul_apply,
      Matrix.one_apply] using hmul
  assoc := by
    let g := formalCoordInv f
    have hg₀ : ∀ k, constantCoeff (g k) = 0 := constantCoeff_formalCoordInv hf₀ hdet
    have hfg : substComp f g = X := substComp_formalCoordInv_right hf₀ hdet
    let x : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inl i))
    let y : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inr i))
    let z : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inr i)
    have hx₀ : ∀ i, constantCoeff (x i) = 0 := fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ i, constantCoeff (y i) = 0 := fun _ ↦ constantCoeff_X _
    have hz₀ : ∀ i, constantCoeff (z i) = 0 := fun _ ↦ constantCoeff_X _
    have eval_toSeries : ∀ (a b : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R),
        (∀ i, constantCoeff (a i) = 0) → (∀ i, constantCoeff (b i) = 0) →
        substComp (substComp g
            (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
              substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))))
          (Sum.elim a b) = substComp g (substComp f a + substComp f b) := by
      intro a b ha hb
      have hab : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim a b s) = 0 := by
        rintro (j | j) <;> simp [ha, hb]
      have hab_s : HasSubst (Sum.elim a b) := hasSubst_of_constantCoeff_zero hab
      have hsum₀ : ∀ k, constantCoeff ((substComp f (fun j ↦ (X (Sum.inl j) :
          MvPowerSeries (σ ⊕ σ) R)) + substComp f (fun j ↦ (X (Sum.inr j) :
          MvPowerSeries (σ ⊕ σ) R))) k) = 0 := fun k ↦ by
        rw [Pi.add_apply, map_add, constantCoeff_substComp f (fun _ ↦ constantCoeff_X _),
          constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀, add_zero]
      rw [substComp_assoc g hsum₀ hab]
      congr 1; funext k
      rw [substComp_apply, Pi.add_apply, subst_add hab_s]
      let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
      let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
      have hxL₀ : ∀ j, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
      have hxR₀ : ∀ j, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
      have ha' := congrFun (substComp_assoc f hxL₀ hab) k
      have hb' := congrFun (substComp_assoc f hxR₀ hab) k
      have hxa : substComp xL (Sum.elim a b) = a :=
        funext fun j ↦ by simp [xL, substComp_apply, subst_X hab_s]
      have hxb : substComp xR (Sum.elim a b) = b :=
        funext fun j ↦ by simp [xR, substComp_apply, subst_X hab_s]
      rw [hxa] at ha'; rw [hxb] at hb'
      exact congrArg₂ (· + ·) (by simpa [substComp_apply, xL] using ha')
        (by simpa [substComp_apply, xR] using hb')
    have hfx₀ : ∀ i, constantCoeff (substComp f x i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp f hx₀, hf₀]
    have hfy₀ : ∀ i, constantCoeff (substComp f y i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp f hy₀, hf₀]
    have hfz₀ : ∀ i, constantCoeff (substComp f z i) = 0 := fun i ↦ by
      rw [constantCoeff_substComp f hz₀, hf₀]
    have hfxy₀ : ∀ i, constantCoeff ((substComp f x + substComp f y) i) = 0 := fun i ↦ by
      rw [Pi.add_apply, map_add, hfx₀, hfy₀, add_zero]
    have hfyz₀ : ∀ i, constantCoeff ((substComp f y + substComp f z) i) = 0 := fun i ↦ by
      rw [Pi.add_apply, map_add, hfy₀, hfz₀, add_zero]
    have hgxy₀ : ∀ i, constantCoeff (substComp g (substComp f x + substComp f y) i) = 0 :=
      fun i ↦ by rw [constantCoeff_substComp g hfxy₀, hg₀]
    have hgyz₀ : ∀ i, constantCoeff (substComp g (substComp f y + substComp f z) i) = 0 :=
      fun i ↦ by rw [constantCoeff_substComp g hfyz₀, hg₀]
    have hL_id : substComp f (substComp g (substComp f x + substComp f y)) =
        substComp f x + substComp f y := by
      rw [← substComp_assoc f hg₀ hfxy₀, hfg, X_substComp hfxy₀]
    have hR_id : substComp f (substComp g (substComp f y + substComp f z)) =
        substComp f y + substComp f z := by
      rw [← substComp_assoc f hg₀ hfyz₀, hfg, X_substComp hfyz₀]
    have h1 := eval_toSeries x y hx₀ hy₀
    have h2 := eval_toSeries y z hy₀ hz₀
    have h3 := eval_toSeries (substComp g (substComp f x + substComp f y)) z hgxy₀ hz₀
    have h4 := eval_toSeries x (substComp g (substComp f y + substComp f z)) hx₀ hgyz₀
    change substComp (substComp g
        (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
          substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))))
        (Sum.elim (substComp (substComp g
          (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
            substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))))
          (Sum.elim x y)) z) =
      substComp (substComp g
        (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
          substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))))
        (Sum.elim x (substComp (substComp g
          (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
            substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))))
          (Sum.elim y z)))
    rw [h1, h2, h3, h4, hL_id, hR_id, add_assoc]

/-- Formula for `(transport f hf₀ hdet).toSeries`. -/
theorem transport_toSeries [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (transport f hf₀ hdet).toSeries = substComp (formalCoordInv f)
      (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
        substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))) := by rfl

/-- Componentwise formula for `(transport f hf₀ hdet).evalPair a b` on constant-free families. -/
theorem transport_evalPair [Fintype σ] {τ : Type*} (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det)
    {a b : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    (transport f hf₀ hdet).evalPair a b =
      substComp (formalCoordInv f) (substComp f a + substComp f b) := by
  have hab : ∀ s : σ ⊕ σ, constantCoeff (Sum.elim a b s) = 0 := by rintro (j | j) <;> simp [ha, hb]
  have hab_s : HasSubst (Sum.elim a b) := hasSubst_of_constantCoeff_zero hab
  have hsum₀ : ∀ k, constantCoeff ((substComp f (fun j ↦ (X (Sum.inl j) :
      MvPowerSeries (σ ⊕ σ) R)) + substComp f (fun j ↦ (X (Sum.inr j) :
      MvPowerSeries (σ ⊕ σ) R))) k) = 0 := fun k ↦ by
    rw [Pi.add_apply, map_add, constantCoeff_substComp f (fun _ ↦ constantCoeff_X _),
      constantCoeff_substComp f (fun _ ↦ constantCoeff_X _), hf₀, add_zero]
  rw [evalPair_def, transport_toSeries, substComp_assoc (formalCoordInv f) hsum₀ hab]
  congr 1; funext k
  rw [substComp_apply, Pi.add_apply, subst_add hab_s]
  let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
  let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
  have hxL₀ : ∀ j, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
  have hxR₀ : ∀ j, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
  have ha' := congrFun (substComp_assoc f hxL₀ hab) k
  have hb' := congrFun (substComp_assoc f hxR₀ hab) k
  have hxa : substComp xL (Sum.elim a b) = a :=
    funext fun j ↦ by simp [xL, substComp_apply, subst_X hab_s]
  have hxb : substComp xR (Sum.elim a b) = b :=
    funext fun j ↦ by simp [xR, substComp_apply, subst_X hab_s]
  rw [hxa] at ha'; rw [hxb] at hb'
  exact congrArg₂ (· + ·) (by simpa [substComp_apply, xL] using ha')
    (by simpa [substComp_apply, xR] using hb')

/-- The coordinate transport `transport f hf₀ hdet` is always commutative. -/
instance instIsCommTransport [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (transport f hf₀ hdet).IsComm where
  comm := by
    have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    rw [transport_evalPair f hf₀ hdet hy₀ hx₀, add_comm]
    exact (transport_evalPair f hf₀ hdet hx₀ hy₀).symm.trans
      (transport f hf₀ hdet).evalPair_X_inl_X_inr

/-- The canonical isomorphism `MvFormalGroupIso (transport f hf₀ hdet) (additive σ R)` given by `f`
and its compositional inverse `formalCoordInv f`. -/
noncomputable def transportIso [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    MvFormalGroupIso (transport f hf₀ hdet) (additive σ R) where
  toHom :=
    { toSeries := f
      zero_constantCoeff := hf₀
      map_law := by
        have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
          fun _ ↦ constantCoeff_X _
        have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
          fun _ ↦ constantCoeff_X _
        have hfL : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R))
            (f i)) = 0 := fun i ↦ by
          rw [← substComp_apply, constantCoeff_substComp f hx₀, hf₀]
        have hfR : ∀ i, constantCoeff (subst (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))
            (f i)) = 0 := fun i ↦ by
          rw [← substComp_apply, constantCoeff_substComp f hy₀, hf₀]
        have hfsum₀ : ∀ i, constantCoeff ((substComp f (fun j ↦ (X (Sum.inl j) :
            MvPowerSeries (σ ⊕ σ) R)) + substComp f (fun j ↦ (X (Sum.inr j) :
            MvPowerSeries (σ ⊕ σ) R))) i) = 0 := fun i ↦ by
          rw [Pi.add_apply, map_add, constantCoeff_substComp f hx₀, constantCoeff_substComp f hy₀,
            hf₀, add_zero]
        have htrans : (transport f hf₀ hdet).toSeries = substComp (formalCoordInv f)
            (substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
              substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R))) :=
          transport_toSeries f hf₀ hdet
        have hcomp : substComp f (transport f hf₀ hdet).toSeries =
            substComp f (fun j ↦ (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R)) +
              substComp f (fun j ↦ (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R)) := by
          rw [htrans, ← substComp_assoc f (constantCoeff_formalCoordInv hf₀ hdet) hfsum₀,
            substComp_formalCoordInv_right hf₀ hdet, X_substComp hfsum₀]
        change substComp f (transport f hf₀ hdet).toSeries = _
        rw [hcomp, additive_evalPair hfL hfR]
        funext i; simp [substComp_apply] }
  invHom :=
    { toSeries := formalCoordInv f
      zero_constantCoeff := constantCoeff_formalCoordInv hf₀ hdet
      map_law := by
        have hg₀ := constantCoeff_formalCoordInv hf₀ hdet
        let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
        let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
        have hxL₀ : ∀ j, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
        have hxR₀ : ∀ j, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
        have hgL : ∀ i, constantCoeff (subst xL (formalCoordInv f i)) = 0 := fun i ↦ by
          rw [← substComp_apply, constantCoeff_substComp _ hxL₀, hg₀]
        have hgR : ∀ i, constantCoeff (subst xR (formalCoordInv f i)) = 0 := fun i ↦ by
          rw [← substComp_apply, constantCoeff_substComp _ hxR₀, hg₀]
        rw [transport_evalPair f hf₀ hdet hgL hgR]
        have hL_eq : (fun k ↦ subst xL (formalCoordInv f k)) =
            substComp (formalCoordInv f) xL := funext fun k ↦ (substComp_apply _ _ k).symm
        have hR_eq : (fun k ↦ subst xR (formalCoordInv f k)) =
            substComp (formalCoordInv f) xR := funext fun k ↦ (substComp_apply _ _ k).symm
        have hsum_eq : substComp f (fun k ↦ subst xL (formalCoordInv f k)) +
            substComp f (fun k ↦ subst xR (formalCoordInv f k)) = (additive σ R).toSeries := by
          rw [hL_eq, hR_eq, ← substComp_assoc f hg₀ hxL₀, ← substComp_assoc f hg₀ hxR₀,
            substComp_formalCoordInv_right hf₀ hdet, X_substComp hxL₀, X_substComp hxR₀]
          funext i; rw [additive_toSeries]; rfl
        rw [hsum_eq] }
  comp_inv := by
    ext i d; rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries,
      substComp_formalCoordInv_right hf₀ hdet]
  inv_comp := by
    ext i d; rw [MvFormalGroupHom.comp_toSeries, MvFormalGroupHom.id_toSeries,
      substComp_formalCoordInv_left hf₀ hdet]

@[simp] theorem transportIso_toHom_toSeries [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (transportIso f hf₀ hdet).toHom.toSeries = f := by rfl

@[simp] theorem transportIso_invHom_toSeries [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (transportIso f hf₀ hdet).invHom.toSeries = formalCoordInv f := by rfl

/-- `transportIso f hf₀ hdet` is a strict isomorphism if and only if `originJacobian f = 1`. -/
theorem isStrict_transportIso_iff [Fintype σ] (f : σ → MvPowerSeries σ R)
    (hf₀ : ∀ i, constantCoeff (f i) = 0) (hdet : IsUnit (originJacobian f).det) :
    (transportIso f hf₀ hdet).IsStrict ↔ originJacobian f = 1 := by
  rw [MvFormalGroupIso.isStrict_iff, MvFormalGroupHom.jacobian_def, transportIso_toHom_toSeries]

/-- **Integral descent of formal group laws**: along an injective ring homomorphism `φ : R ↪ S`,
any family `g : σ → MvPowerSeries (σ ⊕ σ) R` whose coefficientwise `φ`-image is a formal group law
`G` over `S` defines a formal group law `ofMap φ hφ G g hg` over `R`. -/
noncomputable def ofMap [Finite σ] (φ : R →+* S) (hφ : Function.Injective φ)
    (G : MvFormalGroup σ S) (g : σ → MvPowerSeries (σ ⊕ σ) R)
    (hg : ∀ i, MvPowerSeries.map φ (g i) = G.toSeries i) : MvFormalGroup σ R where
  toSeries := g
  zero_constantCoeff i := hφ (by rw [← constantCoeff_map, hg i, G.zero_constantCoeff, map_zero])
  lin_coeff_left i j := hφ (by
    rw [← coeff_map, hg i, G.lin_coeff_left]
    split_ifs <;> simp)
  lin_coeff_right i j := hφ (by
    rw [← coeff_map, hg i, G.lin_coeff_right]
    split_ifs <;> simp)
  assoc := by
    have hg₀ : ∀ i, constantCoeff (g i) = 0 := fun i ↦
      hφ (by rw [← constantCoeff_map, hg i, G.zero_constantCoeff, map_zero])
    let xR : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inl i))
    let yR : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inl (Sum.inr i))
    let zR : σ → MvPowerSeries ((σ ⊕ σ) ⊕ σ) R := fun i ↦ X (Sum.inr i)
    have hxyR : HasSubst (Sum.elim xR yR) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [xR, yR])
    have hyzR : HasSubst (Sum.elim yR zR) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp [yR, zR])
    have hL : HasSubst (Sum.elim (substComp g (Sum.elim xR yR)) zR) :=
      hasSubst_of_constantCoeff_zero fun s ↦ by
        rcases s with j | j
        · rw [Sum.elim_inl, constantCoeff_substComp g (by rintro (k | k) <;> simp [xR, yR]), hg₀]
        · exact constantCoeff_X _
    have hR : HasSubst (Sum.elim xR (substComp g (Sum.elim yR zR))) :=
      hasSubst_of_constantCoeff_zero fun s ↦ by
        rcases s with j | j
        · exact constantCoeff_X _
        · rw [Sum.elim_inr, constantCoeff_substComp g (by rintro (k | k) <;> simp [yR, zR]), hg₀]
    funext i; ext d; apply hφ
    rw [← coeff_map, ← coeff_map, substComp_apply, substComp_apply, map_subst hL, map_subst hR]
    have hGassoc := congrArg (coeff d) (congrFun G.assoc i)
    simp only [substComp_apply] at hGassoc
    have hLHS : subst (fun s ↦ (MvPowerSeries.map φ) (Sum.elim (substComp g (Sum.elim xR yR)) zR s))
        ((MvPowerSeries.map φ) (g i)) =
        subst (Sum.elim (substComp G.toSeries (Sum.elim (fun j ↦ X (Sum.inl (Sum.inl j)))
          (fun j ↦ X (Sum.inl (Sum.inr j))))) (fun j ↦ X (Sum.inr j))) (G.toSeries i) := by
      rw [hg i]; congr 1; funext s; rcases s with j | j
      · simp only [Sum.elim_inl, substComp_apply, map_subst hxyR, hg j]
        congr 1; funext t; rcases t with k | k <;> simp [xR, yR, map_X]
      · simp [zR, map_X]
    have hRHS : subst (fun s ↦ (MvPowerSeries.map φ) (Sum.elim xR (substComp g (Sum.elim yR zR)) s))
        ((MvPowerSeries.map φ) (g i)) =
        subst (Sum.elim (fun j ↦ X (Sum.inl (Sum.inl j)))
          (substComp G.toSeries (Sum.elim (fun j ↦ X (Sum.inl (Sum.inr j)))
          (fun j ↦ X (Sum.inr j))))) (G.toSeries i) := by
      rw [hg i]; congr 1; funext s; rcases s with j | j
      · simp [xR, map_X]
      · simp only [Sum.elim_inr, substComp_apply, map_subst hyzR, hg j]
        congr 1; funext t; rcases t with k | k <;> simp [yR, zR, map_X]
    rw [hLHS, hRHS]
    exact hGassoc

@[simp] theorem ofMap_toSeries [Finite σ] (φ : R →+* S) (hφ : Function.Injective φ)
    (G : MvFormalGroup σ S) (g : σ → MvPowerSeries (σ ⊕ σ) R)
    (hg : ∀ i, MvPowerSeries.map φ (g i) = G.toSeries i) :
    (ofMap φ hφ G g hg).toSeries = g := by rfl

@[simp] theorem map_ofMap [Finite σ] (φ : R →+* S) (hφ : Function.Injective φ)
    (G : MvFormalGroup σ S) (g : σ → MvPowerSeries (σ ⊕ σ) R)
    (hg : ∀ i, MvPowerSeries.map φ (g i) = G.toSeries i) :
    (ofMap φ hφ G g hg).map φ = G := by
  ext i d; simp [hg i]

/-- Descent of commutativity along an injective ring homomorphism `φ : R ↪ S`. -/
theorem isComm_ofMap [Finite σ] {φ : R →+* S} (hφ : Function.Injective φ)
    (F : MvFormalGroup σ R) [(F.map φ).IsComm] : F.IsComm where
  comm := by
    have hx₀ : ∀ j, constantCoeff (X (Sum.inl j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    have hy₀ : ∀ j, constantCoeff (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ) R) = 0 :=
      fun _ ↦ constantCoeff_X _
    funext i; ext d; apply hφ
    have hmap := F.map_evalPair φ hy₀ hx₀ i
    have hcomm := congrArg (coeff d) (congrFun (IsComm.comm (F := F.map φ)) i)
    rw [← coeff_map, ← coeff_map, hmap]
    simpa [map_X] using hcomm

end

end TransportAndDescent

/-! ### Jacobian isomorphism criterion -/

section JacobianCriterion

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

namespace MvFormalGroupHom

/-- A homomorphism `f : F → G` between formal group laws of the same finite dimension `σ`
whose Jacobian determinant is a unit lifts to a formal group isomorphism `MvFormalGroupIso F G`. -/
noncomputable def toIso {F G : MvFormalGroup σ R} (f : MvFormalGroupHom F G)
    (hdet : IsUnit f.jacobian.det) : MvFormalGroupIso F G :=
  let g : σ → MvPowerSeries σ R := formalCoordInv f.toSeries
  have hg₀ : ∀ i, constantCoeff (g i) = 0 :=
    constantCoeff_formalCoordInv f.zero_constantCoeff hdet
  have hfg : substComp f.toSeries g = X :=
    substComp_formalCoordInv_right f.zero_constantCoeff hdet
  have hgf : substComp g f.toSeries = X :=
    substComp_formalCoordInv_left f.zero_constantCoeff hdet
  let gHom : MvFormalGroupHom G F :=
    { toSeries := g
      zero_constantCoeff := hg₀
      map_law := by
        let xL : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inl j)
        let xR : σ → MvPowerSeries (σ ⊕ σ) R := fun j ↦ X (Sum.inr j)
        have hXinl : ∀ j : σ, constantCoeff (xL j) = 0 := fun _ ↦ constantCoeff_X _
        have hXinr : ∀ j : σ, constantCoeff (xR j) = 0 := fun _ ↦ constantCoeff_X _
        have hgL : ∀ i, constantCoeff (subst xL (g i)) = 0 := fun i ↦ by
          rw [← substComp_apply, constantCoeff_substComp g hXinl, hg₀]
        have hgR : ∀ i, constantCoeff (subst xR (g i)) = 0 := fun i ↦ by
          rw [← substComp_apply, constantCoeff_substComp g hXinr, hg₀]
        have hL_eq : (fun k ↦ subst xL (g k)) = substComp g xL :=
          funext fun k ↦ (substComp_apply _ _ k).symm
        have hR_eq : (fun k ↦ subst xR (g k)) = substComp g xR :=
          funext fun k ↦ (substComp_apply _ _ k).symm
        have hfL : ∀ i, substComp f.toSeries (fun k ↦ subst xL (g k)) i = xL i :=
          fun i ↦ by
            have h := congrFun (substComp_assoc f.toSeries hg₀ hXinl) i
            rw [hfg, X_substComp hXinl] at h
            rw [hL_eq]; exact h.symm
        have hfR : ∀ i, substComp f.toSeries (fun k ↦ subst xR (g k)) i = xR i :=
          fun i ↦ by
            have h := congrFun (substComp_assoc f.toSeries hg₀ hXinr) i
            rw [hfg, X_substComp hXinr] at h
            rw [hR_eq]; exact h.symm
        have hf_eq : substComp f.toSeries (F.evalPair
            (fun i ↦ subst xL (g i)) (fun i ↦ subst xR (g i))) = G.toSeries := by
          rw [f.map_evalPair hgL hgR, funext hfL, funext hfR, G.evalPair_X_inl_X_inr]
        have hLHS := congrArg (fun u ↦ substComp g u) hf_eq
        rw [← substComp_assoc g f.zero_constantCoeff (F.constantCoeff_evalPair hgL hgR), hgf,
          X_substComp (F.constantCoeff_evalPair hgL hgR)] at hLHS
        exact hLHS.symm }
  { toHom := f
    invHom := gHom
    comp_inv := by
      ext i d; rw [comp_toSeries, id_toSeries]; exact congrArg (coeff d) (congrFun hfg i)
    inv_comp := by
      ext i d; rw [comp_toSeries, id_toSeries]; exact congrArg (coeff d) (congrFun hgf i) }

@[simp] theorem toIso_toHom {F G : MvFormalGroup σ R} (f : MvFormalGroupHom F G)
    (hdet : IsUnit f.jacobian.det) : (f.toIso hdet).toHom = f := by rfl

@[simp] theorem toIso_invHom_toSeries {F G : MvFormalGroup σ R} (f : MvFormalGroupHom F G)
    (hdet : IsUnit f.jacobian.det) :
    (f.toIso hdet).invHom.toSeries = formalCoordInv f.toSeries := by rfl

/-- **Jacobian isomorphism criterion**: a homomorphism `f : F → G` between formal group laws of
the same finite dimension `σ` extends to an isomorphism `MvFormalGroupIso F G` if and only if
`IsUnit f.jacobian.det`. -/
theorem isIso_iff_isUnit_det_jacobian {F G : MvFormalGroup σ R} (f : MvFormalGroupHom F G) :
    (∃ e : MvFormalGroupIso F G, e.toHom = f) ↔ IsUnit f.jacobian.det := by
  constructor
  · rintro ⟨e, rfl⟩
    have hmul : e.invHom.jacobian * e.toHom.jacobian = 1 := by
      rw [← jacobian_comp, e.inv_comp, jacobian_id]
    exact Matrix.isUnit_det_of_left_inverse hmul
  · intro hdet
    exact ⟨f.toIso hdet, rfl⟩

end MvFormalGroupHom

end JacobianCriterion

end MvFormalGroup
