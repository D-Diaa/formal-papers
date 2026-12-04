module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Center
public import PaperLib.RepresentationTheory.Rep.DrinfeldDouble.Defs
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Action.Rigid
public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Limits
public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Center.Simple
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Drinfeld Center Equivalence and Abelian Structure for `DrinfeldDoubleRep k G`

We construct the canonical $k$-linear braided strong monoidal equivalence between representations
of the Drinfeld double $D(G)$ and the Drinfeld center of `FDRep k G`:

$$\mathrm{drinfeldDoubleEquivCenter} : \mathrm{DrinfeldDoubleRep}\;k\;G \;\simeq\;
  \mathcal{Z}(\mathrm{FDRep}\;k\;G).$$

In the forward direction, a $G$-graded $G$-representation $V = \bigoplus_{g \in G} V_g$ carries the
half-braiding $\beta_{V, W}(v \otimes w) = \sum_{g \in G} (g \cdot w) \otimes p_g(v)$.
In the inverse direction, given $(X, \beta) \in \mathcal{Z}(\mathrm{FDRep}\;k\;G)$, evaluating the
half-braiding $\beta_{X, k[G]}$ at $v \otimes \delta_1$ on the regular representation $k[G]$ yields
$\sum_{g \in G} \delta_g \otimes p_g(v)$, recovering the $G$-grading projections $p_g : X \to X$
by naturality against the counit, comultiplication, right-translation endomorphisms, and evaluation
morphisms of $k[G]$.

Via this equivalence we transport finite limits, finite biproducts, the abelian structure, and
simplicity of the tensor unit from `CategoryTheory.Center (FDRep k G)`.

## Main declarations

* `FDRep.DrinfeldDoubleRep.toCenter`, `FDRep.DrinfeldDoubleRep.fromCenter`:
  the mutually inverse functors between `DrinfeldDoubleRep k G` and `Center (FDRep k G)`.
* `FDRep.drinfeldDoubleEquivCenter`: the $k$-linear braided strong monoidal equivalence
  `DrinfeldDoubleRep k G ≌ Center (FDRep k G)`.
* `FDRep.DrinfeldDoubleRep.instHasFiniteLimits`,
  `FDRep.DrinfeldDoubleRep.instHasFiniteBiproducts`, `FDRep.DrinfeldDoubleRep.instAbelian`:
  abelian category structure on `DrinfeldDoubleRep k G`.
* `FDRep.DrinfeldDoubleRep.instSimpleTensorUnit`: simplicity of `𝟙_ (DrinfeldDoubleRep k G)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open scoped TensorProduct BigOperators

universe u v

namespace FDRep

namespace DrinfeldDoubleRep

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

section ToCenter

/-- Half-braiding on `V.rep : FDRep k G` induced by the $G$-grading of `V`. -/
noncomputable def toHalfBraiding (V : DrinfeldDoubleRep k G) : HalfBraiding V.rep where
  β W := V.halfBraidingIso W
  monoidal W₁ W₂ := Action.Hom.ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' (R := k) (M := V.rep) (N := (W₁ ⊗ W₂ : FDRep k G)) fun v ww ↦ by
      induction ww using TensorProduct.inductionOn with
      | add x y hx hy =>
        have hadd : (v ⊗ₜ[k] (x + y) : ↑V.rep.V ⊗[k] ↑(W₁ ⊗ W₂ : FDRep k G).V) =
            (v ⊗ₜ[k] x) + (v ⊗ₜ[k] y) := TensorProduct.tmul_add v x y
        let fL : (↑V.rep.V ⊗[k] ↑(W₁ ⊗ W₂ : FDRep k G).V) →ₗ[k]
            ↑((W₁ ⊗ W₂) ⊗ V.rep : FDRep k G).V :=
          (V.halfBraidingIso (W₁ ⊗ W₂)).hom.hom.hom.hom
        let fR : (↑V.rep.V ⊗[k] ↑(W₁ ⊗ W₂ : FDRep k G).V) →ₗ[k]
            ↑((W₁ ⊗ W₂) ⊗ V.rep : FDRep k G).V :=
          ((α_ V.rep W₁ W₂).inv ≫ (V.halfBraidingIso W₁).hom ▷ W₂ ≫
            (α_ W₁ V.rep W₂).hom ≫ W₁ ◁ (V.halfBraidingIso W₂).hom ≫
            (α_ W₁ W₂ V.rep).inv).hom.hom.hom
        change fL (v ⊗ₜ[k] (x + y)) = fR (v ⊗ₜ[k] (x + y))
        rw [hadd, map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
      | tmul w₁ w₂ =>
        have hai1 : ∀ (a : V) (b : W₁) (c : W₂),
            (α_ V.rep W₁ W₂).inv.hom.hom.hom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
              (a ⊗ₜ[k] b) ⊗ₜ[k] c := fun _ _ _ ↦ rfl
        have ha2 : ∀ (a : W₁) (b : V) (c : W₂),
            (α_ W₁ V.rep W₂).hom.hom.hom.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
              a ⊗ₜ[k] (b ⊗ₜ[k] c) := fun _ _ _ ↦ rfl
        have hai3 : ∀ (a : W₁) (b : W₂) (c : V),
            (α_ W₁ W₂ V.rep).inv.hom.hom.hom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
              (a ⊗ₜ[k] b) ⊗ₜ[k] c := fun _ _ _ ↦ rfl
        have hwr : ∀ (x : (V.rep ⊗ W₁ : FDRep k G)) (z : W₂),
            ((V.halfBraidingIso W₁).hom ▷ W₂).hom.hom.hom (x ⊗ₜ[k] z) =
              (V.halfBraidingIso W₁).hom.hom.hom.hom x ⊗ₜ[k] z := fun _ _ ↦ rfl
        have hwl : ∀ (x : W₁) (y : (V.rep ⊗ W₂ : FDRep k G)),
            (W₁ ◁ (V.halfBraidingIso W₂).hom).hom.hom.hom (x ⊗ₜ[k] y) =
              x ⊗ₜ[k] (V.halfBraidingIso W₂).hom.hom.hom.hom y := fun _ _ ↦ rfl
        change (V.halfBraidingIso (W₁ ⊗ W₂)).hom.hom.hom.hom (v ⊗ₜ[k] (w₁ ⊗ₜ[k] w₂)) =
          (α_ W₁ W₂ V.rep).inv.hom.hom.hom
            ((W₁ ◁ (V.halfBraidingIso W₂).hom).hom.hom.hom
              ((α_ W₁ V.rep W₂).hom.hom.hom.hom
                (((V.halfBraidingIso W₁).hom ▷ W₂).hom.hom.hom
                  ((α_ V.rep W₁ W₂).inv.hom.hom.hom (v ⊗ₜ[k] (w₁ ⊗ₜ[k] w₂))))))
        rw [halfBraidingIso_hom_tmul, hai1, hwr, halfBraidingIso_hom_tmul, TensorProduct.sum_tmul,
          map_sum, map_sum, map_sum]
        have hL : ∀ g : G, (W₁ ⊗ W₂ : FDRep k G).ρ g (w₁ ⊗ₜ[k] w₂) ⊗ₜ[k] V.proj g v =
            (W₁.ρ g w₁ ⊗ₜ[k] W₂.ρ g w₂) ⊗ₜ[k] V.proj g v := fun g ↦ by
          rw [FDRep.tensor_ρ, TensorProduct.map_tmul]
        have hR : ∀ g : G,
            (α_ W₁ W₂ V.rep).inv.hom.hom.hom
              ((W₁ ◁ (V.halfBraidingIso W₂).hom).hom.hom.hom
                ((α_ W₁ V.rep W₂).hom.hom.hom.hom ((W₁.ρ g w₁ ⊗ₜ[k] V.proj g v) ⊗ₜ[k] w₂))) =
              ∑ h : G, (W₁.ρ g w₁ ⊗ₜ[k] W₂.ρ h w₂) ⊗ₜ[k] V.proj h (V.proj g v) := fun g ↦ by
          rw [ha2, hwl, halfBraidingIso_hom_tmul, TensorProduct.tmul_sum, map_sum]
          exact Finset.sum_congr rfl fun h _ ↦ hai3 ..
        simp_rw [hL, hR]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        symm
        rw [Finset.sum_eq_single g]
        · rw [V.proj_proj_apply]
        · intro h _ hhg
          rw [V.proj_proj_apply_of_ne hhg, TensorProduct.tmul_zero]
        · intro hg; exact absurd (Finset.mem_univ g) hg
  naturality {W₁ W₂} φ := Action.Hom.ext <| FGModuleCat.hom_ext <|
    TensorProduct.ext' (R := k) (M := V.rep) (N := W₁) fun v w ↦ by
      have hwl : ∀ (x : V) (y : W₁),
          (V.rep ◁ φ).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] φ.hom.hom.hom y := fun _ _ ↦ rfl
      have hwr : ∀ (x : W₁) (y : V),
          (φ ▷ V.rep).hom.hom.hom (x ⊗ₜ[k] y) = φ.hom.hom.hom x ⊗ₜ[k] y := fun _ _ ↦ rfl
      change (V.halfBraidingIso W₂).hom.hom.hom.hom ((V.rep ◁ φ).hom.hom.hom (v ⊗ₜ[k] w)) =
        (φ ▷ V.rep).hom.hom.hom ((V.halfBraidingIso W₁).hom.hom.hom.hom (v ⊗ₜ[k] w))
      rw [hwl, halfBraidingIso_hom_tmul, halfBraidingIso_hom_tmul, map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hwr]
      have hcomm := FDRep.hom_hom_hom_comm φ g
      exact congrArg (· ⊗ₜ[k] V.proj g v) (LinearMap.congr_fun hcomm w).symm

variable (k G)

/-- The canonical functor `DrinfeldDoubleRep k G ⥤ Center (FDRep k G)` equipping `V.rep` with its
Yetter--Drinfeld half-braiding `toHalfBraiding V`. -/
noncomputable def toCenter : DrinfeldDoubleRep k G ⥤ Center (FDRep k G) where
  obj V := ⟨V.rep, V.toHalfBraiding⟩
  map {V W} φ :=
    { f := φ.f
      comm := fun U ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
        TensorProduct.ext' (R := k) (M := V.rep) (N := U) fun v u ↦ by
          have hwr : ∀ (x : V) (y : U),
              (φ.f ▷ U).hom.hom.hom (x ⊗ₜ[k] y) = φ.f.hom.hom.hom x ⊗ₜ[k] y := fun _ _ ↦ rfl
          have hwl : ∀ (x : U) (y : V),
              (U ◁ φ.f).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] φ.f.hom.hom.hom y := fun _ _ ↦ rfl
          change (W.halfBraidingIso U).hom.hom.hom.hom ((φ.f ▷ U).hom.hom.hom (v ⊗ₜ[k] u)) =
            (U ◁ φ.f).hom.hom.hom ((V.halfBraidingIso U).hom.hom.hom.hom (v ⊗ₜ[k] u))
          rw [hwr, halfBraidingIso_hom_tmul, halfBraidingIso_hom_tmul, map_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hwl, φ.comm_proj_apply] }
  map_id _ := Center.Hom.ext rfl
  map_comp _ _ := Center.Hom.ext rfl

variable {k G}

@[simp]
theorem toCenter_obj_fst (V : DrinfeldDoubleRep k G) : ((toCenter k G).obj V).1 = V.rep := rfl

@[simp]
theorem toCenter_map_f {V W : DrinfeldDoubleRep k G} (φ : V ⟶ W) :
    ((toCenter k G).map φ).f = φ.f := rfl

instance instAdditiveToCenter : (toCenter k G).Additive where
  map_add := Center.Hom.ext rfl

instance instLinearToCenter : (toCenter k G).Linear k where
  map_smul _ _ := Center.Hom.ext rfl

/-- Strong monoidal structure on `toCenter k G`. -/
noncomputable instance instMonoidalToCenter : (toCenter k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        let fε : 𝟙_ (Center (FDRep k G)) ⟶ (toCenter k G).obj (𝟙_ (DrinfeldDoubleRep k G)) :=
          { f := 𝟙 (𝟙_ (FDRep k G))
            comm := fun U ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
              TensorProduct.ext' (R := k) (M := (𝟙_ (FDRep k G) : FDRep k G)) (N := U) fun c u ↦ by
                classical
                have hwr : ∀ (x : k) (y : U),
                    (𝟙 (𝟙_ (FDRep k G)) ▷ U).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] y := fun _ _ ↦ rfl
                have hwl : ∀ (x : U) (y : k),
                    (U ◁ 𝟙 (𝟙_ (FDRep k G))).hom.hom.hom (x ⊗ₜ[k] y) = x ⊗ₜ[k] y := fun _ _ ↦ rfl
                have hlu : ∀ (x : k) (y : U),
                    (λ_ U).hom.hom.hom.hom (x ⊗ₜ[k] y) = x • y := fun _ _ ↦ rfl
                have hru : ∀ (y : U),
                    (ρ_ U).inv.hom.hom.hom y = y ⊗ₜ[k] (1 : k) := fun _ ↦ rfl
                change ((𝟙_ (DrinfeldDoubleRep k G)).halfBraidingIso U).hom.hom.hom.hom
                    ((𝟙 (𝟙_ (FDRep k G)) ▷ U).hom.hom.hom (c ⊗ₜ[k] u)) =
                  (U ◁ 𝟙 (𝟙_ (FDRep k G))).hom.hom.hom
                    (((ρ_ U).inv).hom.hom.hom ((λ_ U).hom.hom.hom.hom (c ⊗ₜ[k] u)))
                rw [hwr, hlu, hru, hwl, TensorProduct.smul_tmul]
                refine (halfBraidingIso_hom_tmul (𝟙_ (DrinfeldDoubleRep k G)) U c u).trans ?_
                rw [Finset.sum_eq_single (1 : G)]
                · have hp : (𝟙_ (DrinfeldDoubleRep k G)).proj 1 (c : k) = c := by
                    rw [tensorUnit_proj_apply]; simp
                  rw [hp, map_one, one_apply_eq_self, smul_eq_mul, mul_one]
                  rfl
                · intro g _ hg
                  have hp : (𝟙_ (DrinfeldDoubleRep k G)).proj g (c : k) = 0 := by
                    rw [tensorUnit_proj_apply]; simp [hg]; rfl
                  rw [hp, TensorProduct.tmul_zero]
                · intro h1; exact absurd (Finset.mem_univ 1) h1 }
        { hom := fε
          inv :=
            { f := 𝟙 (𝟙_ (FDRep k G))
              comm := fun U ↦ by
                have h := fε.comm U
                let β₁ : (𝟙_ (FDRep k G) ⊗ U : FDRep k G) ⟶ (U ⊗ 𝟙_ (FDRep k G) : FDRep k G) :=
                  ((𝟙_ (Center (FDRep k G))).2.β U).hom
                let β₂ : (𝟙_ (FDRep k G) ⊗ U : FDRep k G) ⟶ (U ⊗ 𝟙_ (FDRep k G) : FDRep k G) :=
                  (((toCenter k G).obj (𝟙_ (DrinfeldDoubleRep k G))).2.β U).hom
                change 𝟙 (𝟙_ (FDRep k G)) ▷ U ≫ β₂ = β₁ ≫ U ◁ 𝟙 (𝟙_ (FDRep k G)) at h
                change 𝟙 (𝟙_ (FDRep k G)) ▷ U ≫ β₁ = β₂ ≫ U ◁ 𝟙 (𝟙_ (FDRep k G))
                rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
                  Category.id_comp, Category.comp_id] at h ⊢
                exact h.symm }
          hom_inv_id := Center.Hom.ext (Category.comp_id _)
          inv_hom_id := Center.Hom.ext (Category.comp_id _) }
      μIso := fun V W ↦
        let fμ : (toCenter k G).obj V ⊗ (toCenter k G).obj W ⟶
            (toCenter k G).obj (V ⊗ W : DrinfeldDoubleRep k G) :=
          { f := 𝟙 (V.rep ⊗ W.rep : FDRep k G)
            comm := fun U ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
              TensorProduct.ext' (R := k) (M := (V.rep ⊗ W.rep : FDRep k G)) (N := U) fun vw u ↦ by
                induction vw using TensorProduct.inductionOn with
                | add x y hx hy =>
                  have hadd : ((x + y) ⊗ₜ[k] u : ↑(V.rep ⊗ W.rep : FDRep k G).V ⊗[k] ↑U.V) =
                      (x ⊗ₜ[k] u) + (y ⊗ₜ[k] u) := TensorProduct.add_tmul x y u
                  let fL : (↑(V.rep ⊗ W.rep : FDRep k G).V ⊗[k] ↑U.V) →ₗ[k]
                      ↑(U ⊗ (V.rep ⊗ W.rep) : FDRep k G).V :=
                    (𝟙 (V.rep ⊗ W.rep : FDRep k G) ▷ U ≫
                      (((toCenter k G).obj (V ⊗ W : DrinfeldDoubleRep k G)).2.β U).hom).hom.hom.hom
                  let fR : (↑(V.rep ⊗ W.rep : FDRep k G).V ⊗[k] ↑U.V) →ₗ[k]
                      ↑(U ⊗ (V.rep ⊗ W.rep) : FDRep k G).V :=
                    ((((toCenter k G).obj V ⊗ (toCenter k G).obj W).2.β U).hom ≫
                      U ◁ 𝟙 (V.rep ⊗ W.rep : FDRep k G)).hom.hom.hom
                  change fL ((x + y) ⊗ₜ[k] u) = fR ((x + y) ⊗ₜ[k] u)
                  rw [hadd, map_add, map_add]
                  exact congrArg₂ (· + ·) hx hy
                | tmul v w =>
                  have ha1 : ∀ (a : V) (b : W) (c : U),
                      (α_ V.rep W.rep U).hom.hom.hom.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
                        a ⊗ₜ[k] (b ⊗ₜ[k] c) := fun _ _ _ ↦ rfl
                  have hai2 : ∀ (a : V) (b : U) (c : W),
                      (α_ V.rep U W.rep).inv.hom.hom.hom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
                        (a ⊗ₜ[k] b) ⊗ₜ[k] c := fun _ _ _ ↦ rfl
                  have ha3 : ∀ (a : U) (b : V) (c : W),
                      (α_ U V.rep W.rep).hom.hom.hom.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
                        a ⊗ₜ[k] (b ⊗ₜ[k] c) := fun _ _ _ ↦ rfl
                  have hwl1 : ∀ (a : V) (y : (W.rep ⊗ U : FDRep k G)),
                      (V.rep ◁ (W.halfBraidingIso U).hom).hom.hom.hom (a ⊗ₜ[k] y) =
                        a ⊗ₜ[k] (W.halfBraidingIso U).hom.hom.hom.hom y := fun _ _ ↦ rfl
                  have hwr2 : ∀ (x : (V.rep ⊗ U : FDRep k G)) (b : W),
                      ((V.halfBraidingIso U).hom ▷ W.rep).hom.hom.hom (x ⊗ₜ[k] b) =
                        (V.halfBraidingIso U).hom.hom.hom.hom x ⊗ₜ[k] b := fun _ _ ↦ rfl
                  have hidL : ∀ (x : (V.rep ⊗ W.rep : FDRep k G)) (y : U),
                      (𝟙 (V.rep ⊗ W.rep : FDRep k G) ▷ U).hom.hom.hom (x ⊗ₜ[k] y) =
                        x ⊗ₜ[k] y := fun _ _ ↦ rfl
                  have hidR : ∀ (y : U) (x : (V.rep ⊗ W.rep : FDRep k G)),
                      (U ◁ 𝟙 (V.rep ⊗ W.rep : FDRep k G)).hom.hom.hom (y ⊗ₜ[k] x) =
                        y ⊗ₜ[k] x := fun _ _ ↦ rfl
                  have hL : ((V ⊗ W : DrinfeldDoubleRep k G).halfBraidingIso U).hom.hom.hom.hom
                        ((v ⊗ₜ[k] w : ↑(V ⊗ W : DrinfeldDoubleRep k G).rep.V) ⊗ₜ[k] u) =
                      ∑ g : G, ∑ a : G, U.ρ g u ⊗ₜ[k] (V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w) := by
                    refine (halfBraidingIso_hom_tmul (V ⊗ W : DrinfeldDoubleRep k G) U
                      (v ⊗ₜ[k] w : ↑(V ⊗ W : DrinfeldDoubleRep k G).rep.V) u).trans ?_
                    refine Finset.sum_congr rfl fun g _ ↦ ?_
                    have hp : (V ⊗ W : DrinfeldDoubleRep k G).proj g (v ⊗ₜ[k] w) =
                        ∑ a : G, V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w :=
                      tensor_proj_tmul V W g v w
                    rw [hp]
                    exact TensorProduct.tmul_sum (U.ρ g u) _ _
                  have hR : ∀ b : G,
                      (U ◁ 𝟙 (V.rep ⊗ W.rep : FDRep k G)).hom.hom.hom
                        ((α_ U V.rep W.rep).hom.hom.hom.hom
                          (((V.halfBraidingIso U).hom ▷ W.rep).hom.hom.hom
                            ((α_ V.rep U W.rep).inv.hom.hom.hom
                              (v ⊗ₜ[k] (U.ρ b u ⊗ₜ[k] W.proj b w))))) =
                        ∑ a : G, U.ρ (a * b) u ⊗ₜ[k] (V.proj a v ⊗ₜ[k] W.proj b w) := fun b ↦ by
                    rw [hai2, hwr2, halfBraidingIso_hom_tmul, TensorProduct.sum_tmul, map_sum,
                      map_sum]
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    rw [ha3, hidR, map_mul, mul_apply_eq_comp]
                  change ((V ⊗ W : DrinfeldDoubleRep k G).halfBraidingIso U).hom.hom.hom.hom
                      ((𝟙 (V.rep ⊗ W.rep : FDRep k G) ▷ U).hom.hom.hom
                        (((v ⊗ₜ[k] w : ↑(V ⊗ W : DrinfeldDoubleRep k G).rep.V) ⊗ₜ[k] u))) =
                    (U ◁ 𝟙 (V.rep ⊗ W.rep : FDRep k G)).hom.hom.hom
                      ((α_ U V.rep W.rep).hom.hom.hom.hom
                        (((V.halfBraidingIso U).hom ▷ W.rep).hom.hom.hom
                          ((α_ V.rep U W.rep).inv.hom.hom.hom
                            ((V.rep ◁ (W.halfBraidingIso U).hom).hom.hom.hom
                              ((α_ V.rep W.rep U).hom.hom.hom.hom ((v ⊗ₜ[k] w) ⊗ₜ[k] u))))))
                  rw [hidL, ha1, hwl1, halfBraidingIso_hom_tmul, TensorProduct.tmul_sum, map_sum,
                    map_sum, map_sum, map_sum]
                  refine hL.trans ?_
                  simp_rw [hR]
                  rw [Finset.sum_comm]
                  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans Finset.sum_comm
                  refine (Equiv.sum_comp (Equiv.mulLeft a) fun g ↦
                    U.ρ g u ⊗ₜ[k] (V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w)).symm.trans ?_
                  exact Finset.sum_congr rfl fun b _ ↦ by simp }
        { hom := fμ
          inv :=
            { f := 𝟙 (V.rep ⊗ W.rep : FDRep k G)
              comm := fun U ↦ by
                have h := fμ.comm U
                let β₁ : ((V.rep ⊗ W.rep) ⊗ U : FDRep k G) ⟶
                    (U ⊗ (V.rep ⊗ W.rep) : FDRep k G) :=
                  (((toCenter k G).obj V ⊗ (toCenter k G).obj W).2.β U).hom
                let β₂ : ((V.rep ⊗ W.rep) ⊗ U : FDRep k G) ⟶
                    (U ⊗ (V.rep ⊗ W.rep) : FDRep k G) :=
                  (((toCenter k G).obj (V ⊗ W : DrinfeldDoubleRep k G)).2.β U).hom
                change 𝟙 (V.rep ⊗ W.rep : FDRep k G) ▷ U ≫ β₂ =
                  β₁ ≫ U ◁ 𝟙 (V.rep ⊗ W.rep : FDRep k G) at h
                change 𝟙 (V.rep ⊗ W.rep : FDRep k G) ▷ U ≫ β₁ =
                  β₂ ≫ U ◁ 𝟙 (V.rep ⊗ W.rep : FDRep k G)
                rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
                  Category.id_comp, Category.comp_id] at h ⊢
                exact h.symm }
          hom_inv_id := Center.Hom.ext (Category.comp_id _)
          inv_hom_id := Center.Hom.ext (Category.comp_id _) }
      μIso_hom_natural_left := fun f X' ↦ Center.Hom.ext (by
        change f.f ▷ X'.rep ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ X'.rep; simp)
      μIso_hom_natural_right := fun X' f ↦ Center.Hom.ext (by
        change X'.rep ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ X'.rep ◁ f.f; simp)
      associativity := fun X Y Z ↦ Center.Hom.ext (by
        change 𝟙 _ ▷ Z.rep ≫ 𝟙 _ ≫ (α_ X.rep Y.rep Z.rep).hom =
          (α_ X.rep Y.rep Z.rep).hom ≫ X.rep ◁ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality := fun X ↦ Center.Hom.ext (by
        change (λ_ X.rep).hom = 𝟙 _ ▷ X.rep ≫ 𝟙 _ ≫ (λ_ X.rep).hom; simp)
      right_unitality := fun X ↦ Center.Hom.ext (by
        change (ρ_ X.rep).hom = X.rep ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.rep).hom; simp) }

theorem toCenter_μ_f (V W : DrinfeldDoubleRep k G) :
    (Functor.LaxMonoidal.μ (toCenter k G) V W).f = 𝟙 (V.rep ⊗ W.rep : FDRep k G) := rfl

/-- `toCenter k G` is a braided monoidal functor. -/
noncomputable instance instBraidedToCenter : (toCenter k G).Braided where
  braided V W := Center.Hom.ext (by
    rw [Center.comp_f, Center.comp_f, toCenter_μ_f, toCenter_μ_f]
    change 𝟙 (V.rep ⊗ W.rep : FDRep k G) ≫ (V.halfBraidingIso W.rep).hom =
      (V.halfBraidingIso W.rep).hom ≫ 𝟙 (W.rep ⊗ V.rep : FDRep k G)
    rw [Category.id_comp, Category.comp_id])

end ToCenter

section FromCenter

variable (k G)

/-- Left regular `G`-representation on `G → k`, universe-polymorphic in `k : Type u` and
`G : Type v`. -/
def leftRegRep : Representation k G (G → k) where
  toFun x :=
    { toFun := fun f t ↦ f (x⁻¹ * t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_assoc]

/-- The left regular representation on `G → k`, shrunk to `FDRep k G`. -/
noncomputable def regRep : FDRep k G :=
  FDRep.ofShrink (leftRegRep k G)

/-- Equivalence of `G`-representations between `regRep k G` and `leftRegRep k G` on `G → k`. -/
noncomputable def regRepEquiv : Representation.Equiv (regRep k G).ρ (leftRegRep k G) :=
  FDRep.ofShrinkEquiv (leftRegRep k G)

variable {k G}

/-- Indicator basis vector $\delta_g \in \mathrm{regRep}\;k\;G$ corresponding to
`Pi.single g 1 : G → k`. -/
noncomputable def regSingle (g : G) : regRep k G :=
  let _ := Classical.decEq G
  (regRepEquiv k G).symm (Pi.single g (1 : k))

theorem regRepEquiv_regSingle (g h : G) :
    (regRepEquiv k G (regSingle (k := k) g)) h =
      let _ := Classical.decEq G
      if h = g then 1 else 0 := by
  classical
  simp [regSingle, Pi.single_apply]

theorem regRepEquiv_ρ (x : G) (r : regRep k G) (t : G) :
    regRepEquiv k G ((regRep k G).ρ x r) t = regRepEquiv k G r (x⁻¹ * t) :=
  congrFun (Representation.IntertwiningMap.isIntertwining
    (regRep k G).ρ (leftRegRep k G) (regRepEquiv k G).toIntertwiningMap x r) t

theorem regRep_ρ_regSingle (x g : G) :
    (regRep k G).ρ x (regSingle (k := k) g) = regSingle (x * g) := by
  classical
  apply (regRepEquiv k G).injective
  funext t
  change regRepEquiv k G ((regRep k G).ρ x (regSingle (k := k) g)) t =
    regRepEquiv k G (regSingle (k := k) (x * g)) t
  rw [regRepEquiv_ρ, regRepEquiv_regSingle, regRepEquiv_regSingle]
  by_cases ht : t = x * g
  · subst ht; simp
  · have hne : x⁻¹ * t ≠ g := fun h ↦ ht (by
      have := congrArg (x * ·) h
      simpa [mul_assoc] using this)
    simp [ht, hne]

theorem regRep_sum_single (r : regRep k G) :
    ∑ g : G, (regRepEquiv k G r g) • regSingle (k := k) g = r := by
  classical
  apply (regRepEquiv k G).injective
  rw [map_sum]
  funext t
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ g : G, regRepEquiv k G r g * regRepEquiv k G (regSingle (k := k) g) t =
    regRepEquiv k G r t
  rw [Finset.sum_eq_single t]
  · rw [regRepEquiv_regSingle]; simp
  · intro g _ hgt
    rw [regRepEquiv_regSingle]
    simp [Ne.symm hgt]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Augmentation counit $\varepsilon : k[G] \to k$ sending $\delta_g \mapsto 1$. -/
noncomputable def regAug : regRep k G ⟶ 𝟙_ (FDRep k G) where
  hom := ⟨ModuleCat.ofHom
    ((∑ g : G, LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
      (regRepEquiv k G).toLinearEquiv.toLinearMap)⟩
  comm x := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (∑ g : G, LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g)
        (regRepEquiv k G ((regRep k G).ρ x r)) =
      (𝟙_ (FDRep k G)).ρ x
        ((∑ g : G, LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) (regRepEquiv k G r))
    rw [LinearMap.sum_apply, LinearMap.sum_apply, FDRep.tensorUnit_ρ, LinearMap.id_apply]
    change (∑ g : G, regRepEquiv k G ((regRep k G).ρ x r) g) =
      ∑ g : G, regRepEquiv k G r g
    simp_rw [regRepEquiv_ρ]
    exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun g ↦ regRepEquiv k G r g)

theorem regAug_apply (r : regRep k G) :
    regAug.hom.hom.hom r = ∑ g : G, regRepEquiv k G r g := by
  change (∑ g : G, LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) (regRepEquiv k G r) = _
  rw [LinearMap.sum_apply]
  rfl

theorem regAug_regSingle (g : G) : regAug.hom.hom.hom (regSingle (k := k) g) = 1 := by
  classical
  rw [regAug_apply]
  simp_rw [regRepEquiv_regSingle]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg; simp [hhg]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Diagonal comultiplication $\Delta : k[G] \to k[G] \otimes k[G]$ sending
$\delta_g \mapsto \delta_g \otimes \delta_g$. -/
noncomputable def regComul : regRep k G ⟶ regRep k G ⊗ regRep k G where
  hom := ⟨ModuleCat.ofHom
    (∑ g : G, LinearMap.smulRight
      ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
        (regRepEquiv k G).toLinearEquiv.toLinearMap)
      (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g))⟩
  comm x := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (∑ g : G, LinearMap.smulRight
        ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
          (regRepEquiv k G).toLinearEquiv.toLinearMap)
        (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g)) ((regRep k G).ρ x r) =
      (regRep k G ⊗ regRep k G : FDRep k G).ρ x
        ((∑ g : G, LinearMap.smulRight
          ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
            (regRepEquiv k G).toLinearEquiv.toLinearMap)
          (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g)) r)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    have hR : ∀ g : G, (regRep k G ⊗ regRep k G : FDRep k G).ρ x
        (regRepEquiv k G r g • (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g)) =
        regRepEquiv k G r g • (regSingle (x * g) ⊗ₜ[k] regSingle (x * g)) := fun g ↦ by
      rw [map_smul, FDRep.tensor_ρ, TensorProduct.map_tmul, regRep_ρ_regSingle]
    change (∑ g : G, regRepEquiv k G ((regRep k G).ρ x r) g •
        (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g)) =
      ∑ g : G, (regRep k G ⊗ regRep k G : FDRep k G).ρ x
        (regRepEquiv k G r g • (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g))
    simp_rw [regRepEquiv_ρ, hR]
    refine (Equiv.sum_comp (Equiv.mulLeft x) fun g ↦
      regRepEquiv k G r (x⁻¹ * g) • (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g)).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ by simp

theorem regComul_apply (r : regRep k G) :
    regComul.hom.hom.hom r =
      ∑ g : G, regRepEquiv k G r g • (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g) := by
  change (∑ g : G, LinearMap.smulRight
    ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
      (regRepEquiv k G).toLinearEquiv.toLinearMap)
    (regSingle (k := k) g ⊗ₜ[k] regSingle (k := k) g)) r = _
  rw [LinearMap.sum_apply]
  rfl

theorem regComul_regSingle (g : G) :
    regComul.hom.hom.hom (regSingle (k := k) g) = regSingle g ⊗ₜ[k] regSingle g := by
  classical
  rw [regComul_apply]
  simp_rw [regRepEquiv_regSingle]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg; simp [hhg]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Right-translation endomorphism $r_y : k[G] \to k[G]$ sending $\delta_g \mapsto \delta_{g y}$,
which is left $G$-equivariant. -/
noncomputable def regRightMul (y : G) : regRep k G ⟶ regRep k G where
  hom := ⟨ModuleCat.ofHom
    (∑ g : G, LinearMap.smulRight
      ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
        (regRepEquiv k G).toLinearEquiv.toLinearMap)
      (regSingle (k := k) (g * y)))⟩
  comm x := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (∑ g : G, LinearMap.smulRight
        ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
          (regRepEquiv k G).toLinearEquiv.toLinearMap)
        (regSingle (k := k) (g * y))) ((regRep k G).ρ x r) =
      (regRep k G).ρ x
        ((∑ g : G, LinearMap.smulRight
          ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
            (regRepEquiv k G).toLinearEquiv.toLinearMap)
          (regSingle (k := k) (g * y))) r)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    have hR : ∀ g : G, (regRep k G).ρ x (regRepEquiv k G r g • regSingle (k := k) (g * y)) =
        regRepEquiv k G r g • regSingle (x * (g * y)) := fun g ↦ by
      rw [map_smul, regRep_ρ_regSingle]
    change (∑ g : G, regRepEquiv k G ((regRep k G).ρ x r) g • regSingle (k := k) (g * y)) =
      ∑ g : G, (regRep k G).ρ x (regRepEquiv k G r g • regSingle (k := k) (g * y))
    simp_rw [regRepEquiv_ρ, hR]
    refine (Equiv.sum_comp (Equiv.mulLeft x) fun g ↦
      regRepEquiv k G r (x⁻¹ * g) • regSingle (k := k) (g * y)).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ by simp [mul_assoc]

theorem regRightMul_apply (y : G) (r : regRep k G) :
    (regRightMul (k := k) y).hom.hom.hom r =
      ∑ g : G, regRepEquiv k G r g • regSingle (k := k) (g * y) := by
  change (∑ g : G, LinearMap.smulRight
    ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
      (regRepEquiv k G).toLinearEquiv.toLinearMap)
    (regSingle (k := k) (g * y))) r = _
  rw [LinearMap.sum_apply]
  rfl

theorem regRightMul_regSingle (y g : G) :
    (regRightMul (k := k) y).hom.hom.hom (regSingle (k := k) g) = regSingle (g * y) := by
  classical
  rw [regRightMul_apply]
  simp_rw [regRepEquiv_regSingle]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg; simp [hhg]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Evaluation morphism $\mathrm{ev}_w : k[G] \to W$ sending $\delta_g \mapsto g \cdot w$. -/
noncomputable def regEval {W : FDRep k G} (w : W) : regRep k G ⟶ W where
  hom := ⟨ModuleCat.ofHom
    (∑ g : G, LinearMap.smulRight
      ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
        (regRepEquiv k G).toLinearEquiv.toLinearMap)
      (W.ρ g w))⟩
  comm x := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (∑ g : G, LinearMap.smulRight
        ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
          (regRepEquiv k G).toLinearEquiv.toLinearMap)
        (W.ρ g w)) ((regRep k G).ρ x r) =
      W.ρ x
        ((∑ g : G, LinearMap.smulRight
          ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
            (regRepEquiv k G).toLinearEquiv.toLinearMap)
          (W.ρ g w)) r)
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    have hR : ∀ g : G, W.ρ x (regRepEquiv k G r g • W.ρ g w) =
        regRepEquiv k G r g • W.ρ (x * g) w := fun g ↦ by
      rw [map_smul, map_mul, mul_apply_eq_comp]
    change (∑ g : G, regRepEquiv k G ((regRep k G).ρ x r) g • W.ρ g w) =
      ∑ g : G, W.ρ x (regRepEquiv k G r g • W.ρ g w)
    simp_rw [regRepEquiv_ρ, hR]
    refine (Equiv.sum_comp (Equiv.mulLeft x) fun g ↦
      regRepEquiv k G r (x⁻¹ * g) • W.ρ g w).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ by simp

theorem regEval_apply {W : FDRep k G} (w : W) (r : regRep k G) :
    (regEval w).hom.hom.hom r = ∑ g : G, regRepEquiv k G r g • W.ρ g w := by
  change (∑ g : G, LinearMap.smulRight
    ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
      (regRepEquiv k G).toLinearEquiv.toLinearMap)
    (W.ρ g w)) r = _
  rw [LinearMap.sum_apply]
  rfl

theorem regEval_regSingle {W : FDRep k G} (w : W) (g : G) :
    (regEval w).hom.hom.hom (regSingle (k := k) g) = W.ρ g w := by
  classical
  rw [regEval_apply]
  simp_rw [regRepEquiv_regSingle]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg; simp [hhg]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Linear functional extracting the $\delta_g$-component of `regRep k G ⊗ W` as a vector in `W`. -/
noncomputable def regCoord (W : FDRep k G) (g : G) :
    (↑(regRep k G ⊗ W : FDRep k G).V) →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap ∘ₗ
    LinearMap.rTensor W
      ((LinearMap.proj (R := k) (φ := fun _ : G ↦ k) g) ∘ₗ
        (regRepEquiv k G).toLinearEquiv.toLinearMap)

theorem regCoord_tmul (W : FDRep k G) (g : G) (r : regRep k G) (w : W) :
    regCoord W g (r ⊗ₜ[k] w) = regRepEquiv k G r g • w := rfl

theorem regCoord_reconstruct (W : FDRep k G) (z : ↑(regRep k G ⊗ W : FDRep k G).V) :
    ∑ g : G, regSingle (k := k) g ⊗ₜ[k] regCoord W g z = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | tmul r w =>
    simp_rw [regCoord_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, regRep_sum_single]

/-- Extracted degree-$g$ projection on an object `X : Center (FDRep k G)`, defined by evaluating
`X.2.β (regRep k G)` at `v ⊗ δ₁` and taking the coefficient of `δ_g`. -/
noncomputable def centerProj (X : Center (FDRep k G)) (g : G) : X.1 →ₗ[k] X.1 where
  toFun v := regCoord X.1 g ((X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)))
  map_add' u v := by
    have hadd : ((u + v) ⊗ₜ[k] regSingle (1 : G) : ↑(X.1 ⊗ regRep k G : FDRep k G).V) =
        (u ⊗ₜ[k] regSingle (1 : G)) + (v ⊗ₜ[k] regSingle (1 : G)) :=
      TensorProduct.add_tmul u v (regSingle (1 : G))
    rw [hadd, map_add, map_add]
  map_smul' c v := by
    have hsm : ((c • v) ⊗ₜ[k] regSingle (1 : G) : ↑(X.1 ⊗ regRep k G : FDRep k G).V) =
        c • (v ⊗ₜ[k] regSingle (1 : G)) :=
      TensorProduct.smul_tmul' c v (regSingle (1 : G))
    rw [hsm, map_smul, map_smul]
    rfl

theorem center_β_reg_single_one (X : Center (FDRep k G)) (v : X.1) :
    (X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)) =
      ∑ g : G, regSingle (k := k) g ⊗ₜ[k] centerProj X g v :=
  (regCoord_reconstruct X.1 _).symm

/-- Naturality of `X.2.β` against `regEval w` recovers the entire half-braiding `X.2.β W` from the
projections `centerProj X g`. -/
theorem center_β_tmul (X : Center (FDRep k G)) (W : FDRep k G) (v : X.1) (w : W) :
    (X.2.β W).hom.hom.hom.hom (v ⊗ₜ[k] w) = ∑ g : G, W.ρ g w ⊗ₜ[k] centerProj X g v := by
  have hnat := congrArg (fun f : X.1 ⊗ regRep k G ⟶ W ⊗ X.1 ↦
    f.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) (X.2.naturality (regEval w))
  have hwl : (X.1 ◁ regEval w).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)) = v ⊗ₜ[k] w := by
    change v ⊗ₜ[k] (regEval w).hom.hom.hom (regSingle (1 : G)) = v ⊗ₜ[k] w
    rw [regEval_regSingle, map_one, one_apply_eq_self]
  have hwr : ∀ (r : regRep k G) (u : X.1),
      (regEval w ▷ X.1).hom.hom.hom (r ⊗ₜ[k] u) = (regEval w).hom.hom.hom r ⊗ₜ[k] u :=
    fun _ _ ↦ rfl
  change (X.2.β W).hom.hom.hom.hom ((X.1 ◁ regEval w).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) =
      (regEval w ▷ X.1).hom.hom.hom
        ((X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) at hnat
  rw [hwl, center_β_reg_single_one, map_sum] at hnat
  refine hnat.trans (Finset.sum_congr rfl fun g _ ↦ ?_)
  rw [hwr, regEval_regSingle]

theorem centerProj_sum (X : Center (FDRep k G)) :
    ∑ g : G, centerProj X g = LinearMap.id := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  have hnat := congrArg (fun f : X.1 ⊗ regRep k G ⟶ 𝟙_ (FDRep k G) ⊗ X.1 ↦
    (λ_ X.1).hom.hom.hom.hom (f.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))))
    (X.2.naturality (regAug (k := k) (G := G)))
  have hwl : (X.1 ◁ regAug).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)) = v ⊗ₜ[k] (1 : k) := by
    change v ⊗ₜ[k] regAug.hom.hom.hom (regSingle (1 : G)) = v ⊗ₜ[k] (1 : k)
    rw [regAug_regSingle]
  have hwr : ∀ (r : regRep k G) (u : X.1),
      (regAug ▷ X.1).hom.hom.hom (r ⊗ₜ[k] u) = regAug.hom.hom.hom r ⊗ₜ[k] u := fun _ _ ↦ rfl
  have hlu : ∀ (c : k) (u : X.1), (λ_ X.1).hom.hom.hom.hom (c ⊗ₜ[k] u) = c • u := fun _ _ ↦ rfl
  have hru : ∀ (u : X.1) (c : k), (ρ_ X.1).hom.hom.hom.hom (u ⊗ₜ[k] c) = c • u := fun _ _ ↦ rfl
  have hunit : (λ_ X.1).hom.hom.hom.hom
      ((X.2.β (𝟙_ (FDRep k G))).hom.hom.hom.hom (v ⊗ₜ[k] (1 : k))) = v := by
    have hβ := congrArg (fun f : X.1 ⊗ 𝟙_ (FDRep k G) ⟶ X.1 ↦ f.hom.hom.hom (v ⊗ₜ[k] (1 : k)))
      (show (X.2.β (𝟙_ (FDRep k G))).hom ≫ (λ_ X.1).hom = (ρ_ X.1).hom by
        rw [HalfBraiding.β_tensorUnit_hom]; simp)
    change (λ_ X.1).hom.hom.hom.hom
      ((X.2.β (𝟙_ (FDRep k G))).hom.hom.hom.hom (v ⊗ₜ[k] (1 : k))) =
      (ρ_ X.1).hom.hom.hom.hom (v ⊗ₜ[k] (1 : k)) at hβ
    rw [hβ, hru, one_smul]
  change (λ_ X.1).hom.hom.hom.hom
      ((X.2.β (𝟙_ (FDRep k G))).hom.hom.hom.hom
        ((X.1 ◁ regAug).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)))) =
    (λ_ X.1).hom.hom.hom.hom
      ((regAug ▷ X.1).hom.hom.hom
        ((X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)))) at hnat
  rw [hwl, hunit, center_β_reg_single_one, map_sum, map_sum] at hnat
  refine Eq.trans ?_ hnat.symm
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hwr, regAug_regSingle, hlu, one_smul]

theorem centerProj_comp (X : Center (FDRep k G)) (g h : G) :
    centerProj X g ∘ₗ centerProj X h =
      let _ := Classical.dec (g = h)
      if g = h then centerProj X g else 0 := by
  classical
  apply LinearMap.ext
  intro v
  have hnat := congrArg (fun f : X.1 ⊗ regRep k G ⟶ (regRep k G ⊗ regRep k G) ⊗ X.1 ↦
    f.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) (X.2.naturality (regComul (k := k) (G := G)))
  have hwl : (X.1 ◁ regComul).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)) =
      v ⊗ₜ[k] (regSingle (1 : G) ⊗ₜ[k] regSingle (1 : G)) := by
    change v ⊗ₜ[k] regComul.hom.hom.hom (regSingle (1 : G)) = _
    rw [regComul_regSingle]
    rfl
  have hwr : ∀ (r : regRep k G) (u : X.1),
      (regComul ▷ X.1).hom.hom.hom (r ⊗ₜ[k] u) = regComul.hom.hom.hom r ⊗ₜ[k] u := fun _ _ ↦ rfl
  have hL : (X.2.β (regRep k G ⊗ regRep k G)).hom.hom.hom.hom
        (v ⊗ₜ[k] (regSingle (1 : G) ⊗ₜ[k] regSingle (1 : G))) =
      ∑ a : G, ∑ b : G,
        (regSingle a ⊗ₜ[k] regSingle b) ⊗ₜ[k] centerProj X b (centerProj X a v) := by
    have hmon := congrArg (fun f : X.1 ⊗ (regRep k G ⊗ regRep k G) ⟶
        (regRep k G ⊗ regRep k G) ⊗ X.1 ↦
        f.hom.hom.hom (v ⊗ₜ[k] (regSingle (1 : G) ⊗ₜ[k] regSingle (1 : G))))
      (X.2.monoidal (regRep k G) (regRep k G))
    have hai1 : ∀ (u : X.1) (r₁ r₂ : regRep k G),
        (α_ X.1 (regRep k G) (regRep k G)).inv.hom.hom.hom (u ⊗ₜ[k] (r₁ ⊗ₜ[k] r₂)) =
          (u ⊗ₜ[k] r₁) ⊗ₜ[k] r₂ := fun _ _ _ ↦ rfl
    have ha2 : ∀ (r₁ : regRep k G) (u : X.1) (r₂ : regRep k G),
        (α_ (regRep k G) X.1 (regRep k G)).hom.hom.hom.hom ((r₁ ⊗ₜ[k] u) ⊗ₜ[k] r₂) =
          r₁ ⊗ₜ[k] (u ⊗ₜ[k] r₂) := fun _ _ _ ↦ rfl
    have hai3 : ∀ (r₁ r₂ : regRep k G) (u : X.1),
        (α_ (regRep k G) (regRep k G) X.1).inv.hom.hom.hom (r₁ ⊗ₜ[k] (r₂ ⊗ₜ[k] u)) =
          (r₁ ⊗ₜ[k] r₂) ⊗ₜ[k] u := fun _ _ _ ↦ rfl
    have hwr1 : ∀ (x : (X.1 ⊗ regRep k G : FDRep k G)) (r₂ : regRep k G),
        ((X.2.β (regRep k G)).hom ▷ regRep k G).hom.hom.hom (x ⊗ₜ[k] r₂) =
          (X.2.β (regRep k G)).hom.hom.hom.hom x ⊗ₜ[k] r₂ := fun _ _ ↦ rfl
    have hwl2 : ∀ (r₁ : regRep k G) (y : (X.1 ⊗ regRep k G : FDRep k G)),
        (regRep k G ◁ (X.2.β (regRep k G)).hom).hom.hom.hom (r₁ ⊗ₜ[k] y) =
          r₁ ⊗ₜ[k] (X.2.β (regRep k G)).hom.hom.hom.hom y := fun _ _ ↦ rfl
    change (X.2.β (regRep k G ⊗ regRep k G)).hom.hom.hom.hom
        (v ⊗ₜ[k] (regSingle (1 : G) ⊗ₜ[k] regSingle (1 : G))) =
      (α_ (regRep k G) (regRep k G) X.1).inv.hom.hom.hom
        ((regRep k G ◁ (X.2.β (regRep k G)).hom).hom.hom.hom
          ((α_ (regRep k G) X.1 (regRep k G)).hom.hom.hom.hom
            (((X.2.β (regRep k G)).hom ▷ regRep k G).hom.hom.hom
              ((α_ X.1 (regRep k G) (regRep k G)).inv.hom.hom.hom
                (v ⊗ₜ[k] (regSingle (1 : G) ⊗ₜ[k] regSingle (1 : G))))))) at hmon
    rw [hai1, hwr1, center_β_reg_single_one, TensorProduct.sum_tmul, map_sum, map_sum,
      map_sum] at hmon
    refine hmon.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [ha2, hwl2, center_β_reg_single_one, TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ hai3 ..
  change (X.2.β (regRep k G ⊗ regRep k G)).hom.hom.hom.hom
      ((X.1 ◁ regComul).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) =
    (regComul ▷ X.1).hom.hom.hom
      ((X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) at hnat
  rw [hwl, hL, center_β_reg_single_one, map_sum] at hnat
  have hR : ∑ a : G, (regComul ▷ X.1).hom.hom.hom (regSingle a ⊗ₜ[k] centerProj X a v) =
      ∑ a : G, (regSingle a ⊗ₜ[k] regSingle a) ⊗ₜ[k] centerProj X a v :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hwr, regComul_regSingle]
  rw [hR] at hnat
  let extract : ↑(((regRep k G ⊗ regRep k G) ⊗ X.1 : FDRep k G).V) →ₗ[k] X.1 :=
    regCoord X.1 g ∘ₗ regCoord (regRep k G ⊗ X.1) h ∘ₗ
      (α_ (regRep k G) (regRep k G) X.1).hom.hom.hom.hom
  have hex : ∀ (a b : G) (u : X.1),
      extract ((regSingle a ⊗ₜ[k] regSingle b) ⊗ₜ[k] u) =
        (if h = a then if g = b then u else 0 else 0) := fun a b u ↦ by
    change regCoord X.1 g
      (regCoord (regRep k G ⊗ X.1) h (regSingle a ⊗ₜ[k] (regSingle b ⊗ₜ[k] u))) = _
    rw [regCoord_tmul, regRepEquiv_regSingle]
    split_ifs with hha hgb
    · rw [one_smul, regCoord_tmul, regRepEquiv_regSingle]
      simp [hgb]
    · rw [one_smul, regCoord_tmul, regRepEquiv_regSingle]
      simp [hgb]
    · rw [zero_smul, map_zero]
  have hval := congrArg extract hnat
  rw [map_sum, map_sum] at hval
  have hvalL : ∑ a : G, extract
      (∑ b : G, (regSingle a ⊗ₜ[k] regSingle b) ⊗ₜ[k] centerProj X b (centerProj X a v)) =
      centerProj X g (centerProj X h v) := by
    rw [Finset.sum_eq_single h]
    · rw [map_sum, Finset.sum_eq_single g]
      · simp [hex]
      · intro b _ hbg; simp [hex, Ne.symm hbg]
      · intro hg; exact absurd (Finset.mem_univ g) hg
    · intro a _ hah
      rw [map_sum]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hex, Ne.symm hah]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  have hvalR : ∑ a : G, extract ((regSingle a ⊗ₜ[k] regSingle a) ⊗ₜ[k] centerProj X a v) =
      if g = h then centerProj X g v else 0 := by
    rw [Finset.sum_eq_single h]
    · simp only [hex, ↓reduceIte]
      split_ifs with hgh
      · subst hgh; rfl
      · rfl
    · intro a _ hah; simp [hex, Ne.symm hah]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  rw [hvalL, hvalR] at hval
  change centerProj X g (centerProj X h v) = _
  split_ifs with hgh
  · exact hval.trans (by simp [hgh])
  · exact hval.trans (by simp [hgh])

theorem centerProj_conj (X : Center (FDRep k G)) (x h : G) :
    X.1.ρ x ∘ₗ centerProj X h = centerProj X (x * h * x⁻¹) ∘ₗ X.1.ρ x := by
  classical
  apply LinearMap.ext
  intro v
  have heq := congrArg (fun f : ↑(X.1 ⊗ regRep k G : FDRep k G).V →ₗ[k]
      ↑(regRep k G ⊗ X.1 : FDRep k G).V ↦
    f (v ⊗ₜ[k] regSingle (1 : G))) (FDRep.hom_hom_hom_comm (X.2.β (regRep k G)).hom x)
  have hnat := congrArg (fun f : X.1 ⊗ regRep k G ⟶ regRep k G ⊗ X.1 ↦
    f.hom.hom.hom (X.1.ρ x v ⊗ₜ[k] regSingle (1 : G)))
    (X.2.naturality (regRightMul (k := k) x))
  have hwl : (X.1 ◁ regRightMul x).hom.hom.hom (X.1.ρ x v ⊗ₜ[k] regSingle (1 : G)) =
      X.1.ρ x v ⊗ₜ[k] regSingle x := by
    change X.1.ρ x v ⊗ₜ[k] (regRightMul x).hom.hom.hom (regSingle (1 : G)) = _
    rw [regRightMul_regSingle, one_mul]
    rfl
  have hwr : ∀ (r : regRep k G) (u : X.1),
      (regRightMul x ▷ X.1).hom.hom.hom (r ⊗ₜ[k] u) =
        (regRightMul x).hom.hom.hom r ⊗ₜ[k] u := fun _ _ ↦ rfl
  change (X.2.β (regRep k G)).hom.hom.hom.hom
      ((X.1 ◁ regRightMul x).hom.hom.hom (X.1.ρ x v ⊗ₜ[k] regSingle (1 : G))) =
    (regRightMul x ▷ X.1).hom.hom.hom
      ((X.2.β (regRep k G)).hom.hom.hom.hom (X.1.ρ x v ⊗ₜ[k] regSingle (1 : G))) at hnat
  rw [hwl, center_β_reg_single_one, map_sum] at hnat
  have hEq1 : (X.1 ⊗ regRep k G : FDRep k G).ρ x (v ⊗ₜ[k] regSingle (1 : G)) =
      X.1.ρ x v ⊗ₜ[k] regSingle x := by
    rw [FDRep.tensor_ρ, TensorProduct.map_tmul, regRep_ρ_regSingle, mul_one]
  change (X.2.β (regRep k G)).hom.hom.hom.hom
      ((X.1 ⊗ regRep k G : FDRep k G).ρ x (v ⊗ₜ[k] regSingle (1 : G))) =
    (regRep k G ⊗ X.1 : FDRep k G).ρ x
      ((X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G))) at heq
  rw [hEq1, center_β_reg_single_one, map_sum] at heq
  have hcomb : ∑ g : G, regSingle (k := k) (x * g) ⊗ₜ[k] X.1.ρ x (centerProj X g v) =
      ∑ g : G, regSingle (k := k) (g * x) ⊗ₜ[k] centerProj X g (X.1.ρ x v) := by
    have h1 : ∑ g : G, (regRep k G ⊗ X.1 : FDRep k G).ρ x
        (regSingle g ⊗ₜ[k] centerProj X g v) =
        ∑ g : G, regSingle (k := k) (x * g) ⊗ₜ[k] X.1.ρ x (centerProj X g v) :=
      Finset.sum_congr rfl fun g _ ↦ by
        rw [FDRep.tensor_ρ, TensorProduct.map_tmul, regRep_ρ_regSingle]
    have h2 : ∑ g : G, (regRightMul x ▷ X.1).hom.hom.hom
        (regSingle g ⊗ₜ[k] centerProj X g (X.1.ρ x v)) =
        ∑ g : G, regSingle (k := k) (g * x) ⊗ₜ[k] centerProj X g (X.1.ρ x v) :=
      Finset.sum_congr rfl fun g _ ↦ by rw [hwr, regRightMul_regSingle]
    rw [← h1, ← heq, hnat, h2]
  have hval := congrArg (regCoord X.1 (x * h)) hcomb
  rw [map_sum, map_sum] at hval
  have hL : ∑ g : G, regCoord X.1 (x * h) (regSingle (x * g) ⊗ₜ[k] X.1.ρ x (centerProj X g v)) =
      X.1.ρ x (centerProj X h v) := by
    rw [Finset.sum_eq_single h]
    · rw [regCoord_tmul, regRepEquiv_regSingle]; simp
    · intro g _ hgh
      have hne : x * h ≠ x * g := fun heq' ↦ hgh (mul_left_cancel heq').symm
      rw [regCoord_tmul, regRepEquiv_regSingle]; simp [hne]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  have hR : ∑ g : G, regCoord X.1 (x * h) (regSingle (g * x) ⊗ₜ[k] centerProj X g (X.1.ρ x v)) =
      centerProj X (x * h * x⁻¹) (X.1.ρ x v) := by
    rw [Finset.sum_eq_single (x * h * x⁻¹)]
    · have hmul : x * h * x⁻¹ * x = x * h := by group
      rw [regCoord_tmul, regRepEquiv_regSingle, hmul]; simp
    · intro g _ hg
      have hne : x * h ≠ g * x := fun heq' ↦ hg (by
        have := congrArg (· * x⁻¹) heq'
        simpa [mul_assoc] using this.symm)
      rw [regCoord_tmul, regRepEquiv_regSingle]; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hL, hR] at hval
  exact hval

variable (k G)

/-- The inverse functor `Center (FDRep k G) ⥤ DrinfeldDoubleRep k G` extracting the $G$-grading
from the half-braiding at the regular representation `regRep k G`. -/
noncomputable def fromCenter : Center (FDRep k G) ⥤ DrinfeldDoubleRep k G where
  obj X :=
    { rep := X.1
      proj := centerProj X
      proj_comp_self := fun g ↦ by
        classical
        simpa using centerProj_comp X g g
      proj_comp_of_ne := fun g h hgh ↦ by
        classical
        simpa [hgh] using centerProj_comp X g h
      sum_proj := centerProj_sum X
      proj_conj := centerProj_conj X }
  map {X Y} φ :=
    { f := φ.f
      comm_proj := fun g ↦ by
        classical
        apply LinearMap.ext
        intro v
        have hcomm := congrArg (fun ψ : X.1 ⊗ regRep k G ⟶ regRep k G ⊗ Y.1 ↦
          regCoord Y.1 g (ψ.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)))) (φ.comm (regRep k G))
        have hwr : (φ.f ▷ regRep k G).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)) =
            φ.f.hom.hom.hom v ⊗ₜ[k] regSingle (1 : G) := rfl
        have hwl : ∀ (r : regRep k G) (u : X.1),
            (regRep k G ◁ φ.f).hom.hom.hom (r ⊗ₜ[k] u) = r ⊗ₜ[k] φ.f.hom.hom.hom u :=
          fun _ _ ↦ rfl
        change regCoord Y.1 g
            ((Y.2.β (regRep k G)).hom.hom.hom.hom
              ((φ.f ▷ regRep k G).hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)))) =
          regCoord Y.1 g
            ((regRep k G ◁ φ.f).hom.hom.hom
              ((X.2.β (regRep k G)).hom.hom.hom.hom (v ⊗ₜ[k] regSingle (1 : G)))) at hcomm
        rw [hwr, center_β_reg_single_one X v, map_sum, map_sum] at hcomm
        have hR : ∑ a : G, regCoord Y.1 g
            ((regRep k G ◁ φ.f).hom.hom.hom (regSingle a ⊗ₜ[k] centerProj X a v)) =
            φ.f.hom.hom.hom (centerProj X g v) := by
          rw [Finset.sum_eq_single g]
          · rw [hwl, regCoord_tmul, regRepEquiv_regSingle]
            simp
          · intro a _ hag
            rw [hwl, regCoord_tmul, regRepEquiv_regSingle]
            simp [Ne.symm hag]
          · intro hg; exact absurd (Finset.mem_univ g) hg
        rw [hR] at hcomm
        exact hcomm.symm }
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

variable {k G}

@[simp]
theorem fromCenter_obj_rep (X : Center (FDRep k G)) : ((fromCenter k G).obj X).rep = X.1 := rfl

@[simp]
theorem fromCenter_map_f {X Y : Center (FDRep k G)} (φ : X ⟶ Y) :
    ((fromCenter k G).map φ).f = φ.f := rfl

/-- Unit isomorphism `V ≅ fromCenter (toCenter V)` for the Drinfeld center equivalence. -/
noncomputable def centerUnitIso (V : DrinfeldDoubleRep k G) :
    V ≅ (fromCenter k G).obj ((toCenter k G).obj V) :=
  isoMk (Iso.refl V.rep) fun g ↦ by
    classical
    apply LinearMap.ext
    intro v
    change V.proj g v =
      regCoord V.rep g ((V.halfBraidingIso (regRep k G)).hom.hom.hom.hom
        (v ⊗ₜ[k] regSingle (1 : G)))
    rw [halfBraidingIso_hom_tmul, map_sum]
    symm
    rw [Finset.sum_eq_single g]
    · rw [regRep_ρ_regSingle, mul_one, regCoord_tmul, regRepEquiv_regSingle]
      simp
    · intro a _ hag
      rw [regRep_ρ_regSingle, mul_one, regCoord_tmul, regRepEquiv_regSingle]
      simp [Ne.symm hag]
    · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Counit isomorphism `toCenter (fromCenter X) ≅ X` for the Drinfeld center equivalence. -/
noncomputable def centerCounitIso (X : Center (FDRep k G)) :
    (toCenter k G).obj ((fromCenter k G).obj X) ≅ X :=
  let fc : (toCenter k G).obj ((fromCenter k G).obj X) ⟶ X :=
    { f := 𝟙 X.1
      comm := fun W ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
        TensorProduct.ext' (R := k) (M := X.1) (N := W) fun v w ↦ by
          have hidL : (𝟙 X.1 ▷ W).hom.hom.hom (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := rfl
          have hidR : ∀ (a : W) (b : X.1), (W ◁ 𝟙 X.1).hom.hom.hom (a ⊗ₜ[k] b) = a ⊗ₜ[k] b :=
            fun _ _ ↦ rfl
          have hhb : (((fromCenter k G).obj X).halfBraidingIso W).hom.hom.hom.hom (v ⊗ₜ[k] w) =
              ∑ g : G, W.ρ g w ⊗ₜ[k] centerProj X g v :=
            halfBraidingIso_hom_tmul ((fromCenter k G).obj X) W v w
          change (X.2.β W).hom.hom.hom.hom ((𝟙 X.1 ▷ W).hom.hom.hom (v ⊗ₜ[k] w)) =
            (W ◁ 𝟙 X.1).hom.hom.hom
              ((((fromCenter k G).obj X).halfBraidingIso W).hom.hom.hom.hom (v ⊗ₜ[k] w))
          rw [hidL, center_β_tmul, hhb, map_sum]
          exact Finset.sum_congr rfl fun g _ ↦ (hidR ..).symm }
  { hom := fc
    inv :=
      { f := 𝟙 X.1
        comm := fun W ↦ by
          have h := fc.comm W
          let β₁ : (X.1 ⊗ W : FDRep k G) ⟶ (W ⊗ X.1 : FDRep k G) :=
            (((toCenter k G).obj ((fromCenter k G).obj X)).2.β W).hom
          let β₂ : (X.1 ⊗ W : FDRep k G) ⟶ (W ⊗ X.1 : FDRep k G) := (X.2.β W).hom
          change 𝟙 X.1 ▷ W ≫ β₂ = β₁ ≫ W ◁ 𝟙 X.1 at h
          change 𝟙 X.1 ▷ W ≫ β₁ = β₂ ≫ W ◁ 𝟙 X.1
          rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, Category.comp_id] at h ⊢
          exact h.symm }
    hom_inv_id := Center.Hom.ext (Category.comp_id _)
    inv_hom_id := Center.Hom.ext (Category.comp_id _) }

end FromCenter

end DrinfeldDoubleRep

section Equivalence

variable (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]

/-- The canonical $k$-linear braided strong monoidal equivalence between finite-dimensional
representations of the Drinfeld double $D(G)$ and the Drinfeld center of `FDRep k G`. -/
noncomputable def drinfeldDoubleEquivCenter :
    DrinfeldDoubleRep k G ≌ CategoryTheory.Center (FDRep k G) where
  functor := DrinfeldDoubleRep.toCenter k G
  inverse := DrinfeldDoubleRep.fromCenter k G
  unitIso := NatIso.ofComponents DrinfeldDoubleRep.centerUnitIso fun φ ↦
    DrinfeldDoubleRep.hom_ext (by
      change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f
      simp)
  counitIso := NatIso.ofComponents DrinfeldDoubleRep.centerCounitIso fun φ ↦
    Center.Hom.ext (by
      change φ.f ≫ 𝟙 _ = 𝟙 _ ≫ φ.f
      simp)
  functor_unitIso_comp X := Center.Hom.ext (by
    change 𝟙 X.rep ≫ 𝟙 X.rep = 𝟙 X.rep
    simp)

/-- The functor of `drinfeldDoubleEquivCenter` is `DrinfeldDoubleRep.toCenter k G`. -/
@[simp]
theorem drinfeldDoubleEquivCenter_functor :
    (drinfeldDoubleEquivCenter k G).functor = DrinfeldDoubleRep.toCenter k G := rfl

/-- The inverse of `drinfeldDoubleEquivCenter` is `DrinfeldDoubleRep.fromCenter k G`. -/
@[simp]
theorem drinfeldDoubleEquivCenter_inverse :
    (drinfeldDoubleEquivCenter k G).inverse = DrinfeldDoubleRep.fromCenter k G := rfl

end Equivalence

namespace DrinfeldDoubleRep

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

section Abelian

/-- `DrinfeldDoubleRep k G` has all finite limits, transported from `Center (FDRep k G)`. -/
noncomputable instance instHasFiniteLimits : HasFiniteLimits (DrinfeldDoubleRep k G) :=
  ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (drinfeldDoubleEquivCenter k G).functor⟩

/-- `DrinfeldDoubleRep k G` has finite products. -/
noncomputable instance instHasFiniteProducts : HasFiniteProducts (DrinfeldDoubleRep k G) :=
  hasFiniteProducts_of_hasFiniteLimits _

/-- `DrinfeldDoubleRep k G` has finite biproducts. -/
noncomputable instance instHasFiniteBiproducts : HasFiniteBiproducts (DrinfeldDoubleRep k G) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- `DrinfeldDoubleRep k G` is an abelian category, transported from `Center (FDRep k G)`. -/
noncomputable instance instAbelian : Abelian (DrinfeldDoubleRep k G) :=
  abelianOfEquivalence (drinfeldDoubleEquivCenter k G).functor

/-- `DrinfeldDoubleRep.forget k G` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsForget :
    PreservesFiniteLimits (forget k G) := by
  have hcomp : (drinfeldDoubleEquivCenter k G).functor ⋙ Center.forget (FDRep k G) = forget k G :=
    rfl
  rw [← hcomp]
  infer_instance

/-- `DrinfeldDoubleRep.forget k G` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget : (forget k G).PreservesMonomorphisms :=
  inferInstance

/-- The tensor unit `𝟙_ (DrinfeldDoubleRep k G)` is a simple object. -/
instance instSimpleTensorUnit : Simple (𝟙_ (DrinfeldDoubleRep k G)) := by
  have hunit : Simple (𝟙_ (FDRep k G)) :=
    (FDRep.simple_iff_isIrreducible (𝟙_ (FDRep k G))).mpr
      (Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self k))
  have hZ : Simple (𝟙_ (Center (FDRep k G))) := Center.instSimpleUnit
  have hobj : Simple ((drinfeldDoubleEquivCenter k G).functor.obj (𝟙_ (DrinfeldDoubleRep k G))) :=
    Simple.of_iso (Functor.Monoidal.εIso (toCenter k G)).symm
  exact (drinfeldDoubleEquivCenter k G).functor.simple_of_simple_obj _

end Abelian

end DrinfeldDoubleRep

end FDRep
