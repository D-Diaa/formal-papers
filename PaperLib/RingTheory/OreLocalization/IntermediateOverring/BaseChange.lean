module

public import PaperLib.RingTheory.OreLocalization.ConductorIdeal

/-!
# Residual Right Ideals, Subring Contraction–Extension, and Right-Module Base Change

This module develops the residual right ideal API (`residualRightIdeal`), contraction and
extension of right ideals along the canonical inclusion `subringInclusion` into an intermediate
subring $T \le Q(R)$ (`comapSubringRightIdeal`, `mapSubringRightIdeal`) with their Galois
adjunction and conductor-ideal compatibility, and the right-module tensor product
`RightModuleTensorProduct` along ring homomorphisms together with its quotient base-change
isomorphisms (`quotientTensorEquivQuotientSpan`, `quotientTensorSubringEquivQuotientMap`).

## Main declarations

- `residualRightIdeal`, `ker_mkQ_comp_mulLeft`, `eq_top_iff_mem_of_residualRightIdeal`: residual
  right ideals $(A :_r b)$ and their lattice and kernel characterizations.
- `subringInclusion`, `comapSubringRightIdeal`, `mapSubringRightIdeal`,
  `mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal`,
  `subringInclusion_mem_mapSubringRightIdeal_of_residual_eq_top`,
  `mul_mem_subring_of_mem_mapSubringRightIdeal_of_le_conductorRightIdeal`,
  `mem_subring_of_mapSubringRightIdeal_conductorRightIdeal_eq_top`: canonical inclusion $R \to T$,
  contraction/extension of right ideals with Galois adjunction, residual extension, and conductor
  membership criteria.
- `tensorRelSubmodule`, `RightModuleTensorProduct`, `RightModuleTensorProduct.tmul`,
  `RightModuleTensorProduct.lift`, `RightModuleTensorProduct.map`,
  `quotientTensorEquivQuotientSpan`, `nontrivial_rightModuleTensorProduct_int`,
  `quotientTensorSubringEquivQuotientMap`: right-module tensor products and quotient base change.
-/

@[expose] public section

open scoped nonZeroDivisors

section ResidualRightIdeal
variable {R : Type*} [Ring R]

/-- Residual right ideal $(A :_r b) = \{r \in R \mid b r \in A\}$ of $A \le R_R$ at $b \in R$. -/
def residualRightIdeal (A : Submodule Rᵐᵒᵖ R) (b : R) : Submodule Rᵐᵒᵖ R :=
  A.comap (LinearMap.mulLeft Rᵐᵒᵖ b)

/-- Definitional unfolding of `residualRightIdeal`. -/
theorem residualRightIdeal_def (A : Submodule Rᵐᵒᵖ R) (b : R) :
    residualRightIdeal A b = A.comap (LinearMap.mulLeft Rᵐᵒᵖ b) := rfl

/-- Membership in `residualRightIdeal A b` holds iff `b * r ∈ A`. -/
@[simp, grind =] theorem mem_residualRightIdeal_iff {A : Submodule Rᵐᵒᵖ R} {b r : R} :
    r ∈ residualRightIdeal A b ↔ b * r ∈ A := Iff.rfl

/-- `(A :_r b)` equals the kernel of $R \xrightarrow{b \cdot -} R \twoheadrightarrow R / A$. -/
@[simp] theorem ker_mkQ_comp_mulLeft (A : Submodule Rᵐᵒᵖ R) (b : R) :
    LinearMap.ker (A.mkQ.comp (LinearMap.mulLeft Rᵐᵒᵖ b)) = residualRightIdeal A b := by ext r; simp

/-- The residual right ideal `(b : ⊤)_R` equals `⊤`. -/
@[simp] theorem residualRightIdeal_top (b : R) :
    residualRightIdeal (⊤ : Submodule Rᵐᵒᵖ R) b = ⊤ := by ext; simp

/-- The residual right ideal `(0 : A)_R` at `0` equals `⊤`. -/
@[simp] theorem residualRightIdeal_zero_right (A : Submodule Rᵐᵒᵖ R) :
    residualRightIdeal A 0 = ⊤ := by ext; simp

/-- The residual right ideal `(1 : A)_R` at `1` equals `A`. -/
@[simp] theorem residualRightIdeal_one_right (A : Submodule Rᵐᵒᵖ R) :
    residualRightIdeal A 1 = A := by ext; simp

/-- Monotonicity of `residualRightIdeal` in the right ideal $A$. -/
theorem residualRightIdeal_mono {A₁ A₂ : Submodule Rᵐᵒᵖ R} (h : A₁ ≤ A₂) (b : R) :
    residualRightIdeal A₁ b ≤ residualRightIdeal A₂ b := fun _ hr ↦ h hr

/-- `residualRightIdeal` distributes over binary intersections `A₁ ⊓ A₂`. -/
@[simp] theorem residualRightIdeal_inf (A₁ A₂ : Submodule Rᵐᵒᵖ R) (b : R) :
    residualRightIdeal (A₁ ⊓ A₂) b = residualRightIdeal A₁ b ⊓ residualRightIdeal A₂ b := rfl

/-- `residualRightIdeal A b = ⊤` holds if and only if $b \in A$. -/
theorem eq_top_iff_mem_of_residualRightIdeal (A : Submodule Rᵐᵒᵖ R) (b : R) :
    residualRightIdeal A b = ⊤ ↔ b ∈ A :=
  ⟨fun h ↦ by simpa using (h ▸ Submodule.mem_top : (1 : R) ∈ residualRightIdeal A b),
   fun hb ↦ Submodule.eq_top_iff'.mpr fun r ↦ by
     simpa [mem_residualRightIdeal_iff] using A.smul_mem (MulOpposite.op r) hb⟩
end ResidualRightIdeal

section SubringRightIdeals
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]

/-- Canonical ring homomorphism $j_T : R \to+* T$ into an intermediate subring $T \le Q(R)$. -/
def subringInclusion (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) : R →+* T :=
  (OreLocalization.numeratorRingHom (R := R) (S := R⁰)).codRestrict T fun r ↦ hRT ⟨r, rfl⟩

/-- Definitional unfolding of `subringInclusion`. -/
theorem subringInclusion_def (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    subringInclusion T hRT = (OreLocalization.numeratorRingHom (R := R) (S := R⁰)).codRestrict T
      fun r ↦ hRT ⟨r, rfl⟩ := rfl

/-- Coercion of `subringInclusion T hRT r` to `GoldieQuotient R` equals `numeratorRingHom r`. -/
@[simp, grind =] theorem coe_subringInclusion (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) (r : R) :
    (subringInclusion T hRT r : GoldieQuotient R) = OreLocalization.numeratorRingHom r := rfl

/-- The canonical subring inclusion `subringInclusion T hRT : R →+* T` is injective. -/
theorem subringInclusion_injective (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    Function.Injective (subringInclusion T hRT) :=
  fun _ _ h ↦ GoldieQuotient.numeratorRingHom_injective (congr_arg Subtype.val h)

/-- `subringInclusion T hRT r` vanishes if and only if `r = 0`. -/
@[simp, grind =] theorem subringInclusion_eq_zero_iff (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) {r : R} :
    subringInclusion T hRT r = 0 ↔ r = 0 :=
  map_eq_zero_iff (subringInclusion T hRT) (subringInclusion_injective T hRT)

/-- Contraction $J \cap R = \{r \in R \mid j_T(r) \in J\}$ of a right ideal $J \le T_T$ to $R$. -/
def comapSubringRightIdeal (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (J : Submodule Tᵐᵒᵖ T) : Submodule Rᵐᵒᵖ R where
  carrier := {r : R | subringInclusion T hRT r ∈ J}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by simpa only [Set.mem_ofPred_eq, map_add] using J.add_mem ha hb
  smul_mem' c r hr := by
    induction c using MulOpposite.rec' with | h c =>
    simpa only [Set.mem_ofPred_eq, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul]
      using J.smul_mem (MulOpposite.op (subringInclusion T hRT c)) hr

/-- Carrier characterization of `comapSubringRightIdeal`. -/
theorem comapSubringRightIdeal_def (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (J : Submodule Tᵐᵒᵖ T) :
    (comapSubringRightIdeal T hRT J : Set R) = {r : R | subringInclusion T hRT r ∈ J} := rfl

/-- Membership in `comapSubringRightIdeal T hRT J` holds iff `subringInclusion T hRT r ∈ J`. -/
@[simp, grind =] theorem mem_comapSubringRightIdeal_iff (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {J : Submodule Tᵐᵒᵖ T} {r : R} :
    r ∈ comapSubringRightIdeal T hRT J ↔ subringInclusion T hRT r ∈ J := Iff.rfl

/-- Contracting `⊤ : Submodule Tᵐᵒᵖ T` to `R` yields `⊤`. -/
@[simp] theorem comapSubringRightIdeal_top (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    comapSubringRightIdeal T hRT ⊤ = ⊤ := rfl

/-- Contracting `⊥ : Submodule Tᵐᵒᵖ T` to `R` yields `⊥`. -/
@[simp] theorem comapSubringRightIdeal_bot (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    comapSubringRightIdeal T hRT ⊥ = ⊥ := by ext r; simp

/-- Monotonicity of `comapSubringRightIdeal`. -/
theorem comapSubringRightIdeal_mono (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {J₁ J₂ : Submodule Tᵐᵒᵖ T} (h : J₁ ≤ J₂) :
    comapSubringRightIdeal T hRT J₁ ≤ comapSubringRightIdeal T hRT J₂ := fun _ hr ↦ h hr

/-- Extension $I \cdot T$ of a right ideal $I \le R_R$ to a right ideal of $T$. -/
def mapSubringRightIdeal (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) : Submodule Tᵐᵒᵖ T :=
  Submodule.span Tᵐᵒᵖ (subringInclusion T hRT '' (I : Set R))

/-- Definitional unfolding of `mapSubringRightIdeal`. -/
theorem mapSubringRightIdeal_def (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) : mapSubringRightIdeal T hRT I =
      Submodule.span Tᵐᵒᵖ (subringInclusion T hRT '' (I : Set R)) := rfl

/-- Every element $r \in I$ maps into `mapSubringRightIdeal T hRT I` under `subringInclusion`. -/
theorem subringInclusion_mem_mapSubringRightIdeal (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {I : Submodule Rᵐᵒᵖ R} {r : R} (hr : r ∈ I) :
    subringInclusion T hRT r ∈ mapSubringRightIdeal T hRT I := Submodule.subset_span ⟨r, hr, rfl⟩

/-- Extending `⊥ : Submodule Rᵐᵒᵖ R` to `T` yields `⊥`. -/
@[simp] theorem mapSubringRightIdeal_bot (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    mapSubringRightIdeal T hRT ⊥ = ⊥ := by simp [mapSubringRightIdeal_def]

/-- Extending `⊤ : Submodule Rᵐᵒᵖ R` to `T` yields `⊤`. -/
@[simp] theorem mapSubringRightIdeal_top (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    mapSubringRightIdeal T hRT ⊤ = ⊤ := by
  rw [Submodule.eq_top_iff']; intro t; simpa using (mapSubringRightIdeal T hRT ⊤).smul_mem
    (MulOpposite.op t) (subringInclusion_mem_mapSubringRightIdeal T hRT (r := 1) Submodule.mem_top)

/-- Galois adjunction $I T \le J \iff I \le J \cap R$ between extension and contraction. -/
@[simp, grind =] theorem mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {I : Submodule Rᵐᵒᵖ R} {J : Submodule Tᵐᵒᵖ T} :
    mapSubringRightIdeal T hRT I ≤ J ↔ I ≤ comapSubringRightIdeal T hRT J := by
  rw [mapSubringRightIdeal_def, Submodule.span_le, Set.image_subset_iff]; rfl

/-- Unit $I \le (I T) \cap R$ of the Galois adjunction between extension and contraction. -/
theorem le_comapSubringRightIdeal_mapSubringRightIdeal (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) : I ≤ comapSubringRightIdeal T hRT (mapSubringRightIdeal T hRT I) :=
  (mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal T hRT).mp le_rfl

/-- Monotonicity of `mapSubringRightIdeal`. -/
theorem mapSubringRightIdeal_mono (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {I₁ I₂ : Submodule Rᵐᵒᵖ R} (h : I₁ ≤ I₂) :
    mapSubringRightIdeal T hRT I₁ ≤ mapSubringRightIdeal T hRT I₂ :=
  Submodule.span_mono (Set.image_mono h)

/-- Extension of `(A :_r b)` to $T$ is contained in `(A T :_r j_T(b))`. -/
theorem mapSubringRightIdeal_residualRightIdeal_le (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (A : Submodule Rᵐᵒᵖ R) (b : R) :
    mapSubringRightIdeal T hRT (residualRightIdeal A b) ≤
      residualRightIdeal (mapSubringRightIdeal T hRT A) (subringInclusion T hRT b) := by
  rw [mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal]
  intro r hr; rw [mem_comapSubringRightIdeal_iff, mem_residualRightIdeal_iff, ← map_mul]
  exact subringInclusion_mem_mapSubringRightIdeal T hRT hr

/-- If `(A :_r b)` extends to $\top$ in $T$, then $j_T(b) \in A T$. -/
theorem subringInclusion_mem_mapSubringRightIdeal_of_residual_eq_top
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (A : Submodule Rᵐᵒᵖ R) (b : R)
    (htop : mapSubringRightIdeal T hRT (residualRightIdeal A b) = ⊤) :
    subringInclusion T hRT b ∈ mapSubringRightIdeal T hRT A := by
  simpa using mapSubringRightIdeal_residualRightIdeal_le T hRT A b
    (htop ▸ Submodule.mem_top : (1 : T) ∈ mapSubringRightIdeal T hRT (residualRightIdeal A b))

/-- If $I \le I_R(s)$ and $t \in I T$, then $s t \in T$. -/
theorem mul_mem_subring_of_mem_mapSubringRightIdeal_of_le_conductorRightIdeal
    {T : Subring (GoldieQuotient R)}
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {I : Submodule Rᵐᵒᵖ R} {s : GoldieQuotient R} (hle : I ≤ conductorRightIdeal R s)
    {t : T} (ht : t ∈ mapSubringRightIdeal T hRT I) : s * t.1 ∈ T := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨r, hrI, rfl⟩; have hrs := hle hrI
    rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff] at hrs
    rcases hrs with ⟨d, hd⟩; exact coe_subringInclusion T hRT r ▸ hd ▸ hRT ⟨d, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Subring.coe_add, mul_add]; exact T.add_mem hx hy
  | smul c x _ hx =>
    induction c using MulOpposite.rec' with | h c =>
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Subring.coe_mul, ← mul_assoc]
    exact T.mul_mem hx c.2

/-- Any $s \in Q(R)$ whose conductor right ideal extends to $\top$ in $T$ belongs to $T$. -/
theorem mem_subring_of_mapSubringRightIdeal_conductorRightIdeal_eq_top
    {T : Subring (GoldieQuotient R)}
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {s : GoldieQuotient R}
    (htop : mapSubringRightIdeal T hRT (conductorRightIdeal R s) = ⊤) : s ∈ T := by
  simpa using mul_mem_subring_of_mem_mapSubringRightIdeal_of_le_conductorRightIdeal hRT le_rfl
    (t := 1) (htop ▸ Submodule.mem_top)
end SubringRightIdeals

section RightModuleBaseChange
variable {R S : Type*} [Ring R] [Ring S]

/-- Right $S$-submodule of $M \to_0 S^{\mathrm{op}}$ generated by the additivity and $R$-balancing
relations for a right $R$-module $M$ along $f : R \to+* S$. -/
noncomputable def tensorRelSubmodule (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] (f : R →+* S) :
    Submodule Sᵐᵒᵖ (M →₀ Sᵐᵒᵖ) := Submodule.span Sᵐᵒᵖ
    ({g : M →₀ Sᵐᵒᵖ | ∃ m₁ m₂ : M,
        g = Finsupp.single (m₁ + m₂) 1 - Finsupp.single m₁ 1 - Finsupp.single m₂ 1} ∪
     {g : M →₀ Sᵐᵒᵖ | ∃ (m : M) (r : R),
        g = Finsupp.single (MulOpposite.op r • m) 1 - Finsupp.single m (MulOpposite.op (f r))})

/-- Definitional unfolding of `tensorRelSubmodule`. -/
theorem tensorRelSubmodule_def (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] (f : R →+* S) :
    tensorRelSubmodule M f = Submodule.span Sᵐᵒᵖ
      ({g : M →₀ Sᵐᵒᵖ | ∃ m₁ m₂ : M,
          g = Finsupp.single (m₁ + m₂) 1 - Finsupp.single m₁ 1 - Finsupp.single m₂ 1} ∪
       {g : M →₀ Sᵐᵒᵖ | ∃ (m : M) (r : R),
          g = Finsupp.single (MulOpposite.op r • m) 1 -
            Finsupp.single m (MulOpposite.op (f r))}) := rfl

/-- Right-module tensor product $M \otimes_R S$ of a right $R$-module $M$ along $f : R \to+* S$. -/
abbrev RightModuleTensorProduct (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] (f : R →+* S) :
    Type _ := (M →₀ Sᵐᵒᵖ) ⧸ tensorRelSubmodule M f

/-- Definitional unfolding of `RightModuleTensorProduct`. -/
theorem RightModuleTensorProduct.def (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] (f : R →+* S) :
    RightModuleTensorProduct M f = ((M →₀ Sᵐᵒᵖ) ⧸ tensorRelSubmodule M f) := rfl

/-- Pure tensor map $s \mapsto m \otimes_R s$ in `RightModuleTensorProduct M f`. -/
noncomputable def RightModuleTensorProduct.tmul {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : R →+* S) (m : M) : S →ₗ[Sᵐᵒᵖ] RightModuleTensorProduct M f :=
  (tensorRelSubmodule M f).mkQ.comp
    ((Finsupp.lsingle m).comp (MulOpposite.opLinearEquiv Sᵐᵒᵖ).toLinearMap)

/-- Definitional unfolding of `RightModuleTensorProduct.tmul`. -/
theorem RightModuleTensorProduct.tmul_def {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : R →+* S) (m : M) : RightModuleTensorProduct.tmul f m =
      (tensorRelSubmodule M f).mkQ.comp
        ((Finsupp.lsingle m).comp (MulOpposite.opLinearEquiv Sᵐᵒᵖ).toLinearMap) := rfl

/-- Right $R$-scalar multiplication balances across `RightModuleTensorProduct.tmul` via $f$. -/
@[simp, grind =] theorem RightModuleTensorProduct.smul_tmul {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) (m : M) (r : R) (s : S) :
    RightModuleTensorProduct.tmul f (MulOpposite.op r • m) s =
      RightModuleTensorProduct.tmul f m (f r * s) := by
  have hrel : Finsupp.single (MulOpposite.op r • m) 1 -
      Finsupp.single m (MulOpposite.op (f r)) ∈ tensorRelSubmodule M f :=
    Submodule.subset_span (Or.inr ⟨m, r, rfl⟩)
  have h1 : RightModuleTensorProduct.tmul f (MulOpposite.op r • m) 1 =
      RightModuleTensorProduct.tmul f m (f r) := by
    simpa [RightModuleTensorProduct.tmul_def] using
      (Submodule.Quotient.eq (tensorRelSubmodule M f)).mpr hrel
  simpa [← LinearMap.map_smul, MulOpposite.smul_eq_mul_unop] using
    congr_arg (MulOpposite.op s • ·) h1

/-- Additivity of `RightModuleTensorProduct.tmul` in the first argument. -/
@[simp, grind =] theorem RightModuleTensorProduct.add_tmul {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) (m₁ m₂ : M) (s : S) :
    RightModuleTensorProduct.tmul f (m₁ + m₂) s =
      RightModuleTensorProduct.tmul f m₁ s + RightModuleTensorProduct.tmul f m₂ s := by
  have hrel : Finsupp.single (m₁ + m₂) 1 - Finsupp.single m₁ 1 - Finsupp.single m₂ 1 ∈
      tensorRelSubmodule M f := Submodule.subset_span (Or.inl ⟨m₁, m₂, rfl⟩)
  have h1 : RightModuleTensorProduct.tmul f (m₁ + m₂) 1 =
      RightModuleTensorProduct.tmul f m₁ 1 + RightModuleTensorProduct.tmul f m₂ 1 := by
    simpa [RightModuleTensorProduct.tmul_def, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq,
      sub_add_eq_sub_sub] using hrel
  simpa [smul_add, ← LinearMap.map_smul, MulOpposite.smul_eq_mul_unop] using
    congr_arg (MulOpposite.op s • ·) h1

/-- Pure tensor with `0 : M` on the left vanishes in `RightModuleTensorProduct M f`. -/
@[simp, grind =] theorem RightModuleTensorProduct.zero_tmul {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) (s : S) : RightModuleTensorProduct.tmul f (0 : M) s = 0 := by
  have h := RightModuleTensorProduct.add_tmul f (0 : M) 0 s
  rw [add_zero] at h; exact add_eq_left.mp h.symm

/-- Negation in the left factor of `RightModuleTensorProduct.tmul`. -/
@[simp, grind =] theorem RightModuleTensorProduct.neg_tmul {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) (m : M) (s : S) :
    RightModuleTensorProduct.tmul f (-m) s = -RightModuleTensorProduct.tmul f m s :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← RightModuleTensorProduct.add_tmul, neg_add_cancel, RightModuleTensorProduct.zero_tmul]

/-- Subtraction in the left factor of `RightModuleTensorProduct.tmul`. -/
@[simp, grind =] theorem RightModuleTensorProduct.sub_tmul {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) (m₁ m₂ : M) (s : S) :
    RightModuleTensorProduct.tmul f (m₁ - m₂) s =
      RightModuleTensorProduct.tmul f m₁ s - RightModuleTensorProduct.tmul f m₂ s := by
  rw [sub_eq_add_neg, RightModuleTensorProduct.add_tmul, RightModuleTensorProduct.neg_tmul,
    ← sub_eq_add_neg]

/-- Induction principle for `RightModuleTensorProduct`. -/
theorem RightModuleTensorProduct.induction_on {M : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    {f : R →+* S} {p : RightModuleTensorProduct M f → Prop} (x : RightModuleTensorProduct M f)
    (zero : p 0) (tmul : ∀ (m : M) (s : S), p (RightModuleTensorProduct.tmul f m s))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction g using Finsupp.induction_linear with
  | zero => simpa only [Submodule.Quotient.mk_zero] using zero
  | add g₁ g₂ hg₁ hg₂ => rw [Submodule.Quotient.mk_add]; exact add _ _ hg₁ hg₂
  | single m c => induction c using MulOpposite.rec' with | h s => exact tmul m s

/-- Right $S$-linear maps out of `RightModuleTensorProduct` are determined on pure tensors. -/
theorem RightModuleTensorProduct.ext {M N : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    {f : R →+* S} [AddCommGroup N] [Module Sᵐᵒᵖ N]
    {g₁ g₂ : RightModuleTensorProduct M f →ₗ[Sᵐᵒᵖ] N}
    (h : ∀ (m : M) (s : S),
      g₁ (RightModuleTensorProduct.tmul f m s) = g₂ (RightModuleTensorProduct.tmul f m s)) :
    g₁ = g₂ :=
  LinearMap.ext fun x ↦ RightModuleTensorProduct.induction_on (p := fun x ↦ g₁ x = g₂ x) x
    (by rw [map_zero, map_zero]) h fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]

/-- Universal property of `RightModuleTensorProduct`: an additive map $v : M \to N$ satisfying
$v(m \cdot r) = v(m) \cdot f(r)$ descends to $M \otimes_R S \to_S N$. -/
noncomputable def RightModuleTensorProduct.lift {M N : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : R →+* S) [AddCommGroup N] [Module Sᵐᵒᵖ N] (v : M → N)
    (hadd : ∀ m₁ m₂ : M, v (m₁ + m₂) = v m₁ + v m₂)
    (hsmul : ∀ (m : M) (r : R), v (MulOpposite.op r • m) = MulOpposite.op (f r) • v m) :
    RightModuleTensorProduct M f →ₗ[Sᵐᵒᵖ] N :=
  Submodule.liftQ (tensorRelSubmodule M f) (Finsupp.linearCombination Sᵐᵒᵖ v) <| by
    rw [tensorRelSubmodule_def, Submodule.span_le]
    rintro _ (⟨m₁, m₂, rfl⟩ | ⟨m, r, rfl⟩) <;> simp [hadd, hsmul]

/-- Definitional unfolding of `RightModuleTensorProduct.lift`. -/
theorem RightModuleTensorProduct.lift_def {M N : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : R →+* S) [AddCommGroup N] [Module Sᵐᵒᵖ N] (v : M → N)
    (hadd : ∀ m₁ m₂ : M, v (m₁ + m₂) = v m₁ + v m₂)
    (hsmul : ∀ (m : M) (r : R), v (MulOpposite.op r • m) = MulOpposite.op (f r) • v m) :
    RightModuleTensorProduct.lift f v hadd hsmul =
      Submodule.liftQ (tensorRelSubmodule M f) (Finsupp.linearCombination Sᵐᵒᵖ v) (by
        rw [tensorRelSubmodule_def, Submodule.span_le]
        rintro _ (⟨m₁, m₂, rfl⟩ | ⟨m, r, rfl⟩) <;> simp [hadd, hsmul]) := rfl

/-- Evaluation of `RightModuleTensorProduct.lift` on a pure tensor `tmul f m s`. -/
@[simp, grind =] theorem RightModuleTensorProduct.lift_tmul {M N : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) [AddCommGroup N] [Module Sᵐᵒᵖ N] (v : M → N)
    (hadd : ∀ m₁ m₂ : M, v (m₁ + m₂) = v m₁ + v m₂)
    (hsmul : ∀ (m : M) (r : R), v (MulOpposite.op r • m) = MulOpposite.op (f r) • v m)
    (m : M) (s : S) :
    RightModuleTensorProduct.lift f v hadd hsmul (RightModuleTensorProduct.tmul f m s) =
      MulOpposite.op s • v m := by simp [RightModuleTensorProduct.lift_def, tmul_def]

/-- Uniqueness of `RightModuleTensorProduct.lift`. -/
theorem RightModuleTensorProduct.lift_unique {M N : Type*} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : R →+* S) [AddCommGroup N] [Module Sᵐᵒᵖ N] (v : M → N)
    (hadd : ∀ m₁ m₂ : M, v (m₁ + m₂) = v m₁ + v m₂)
    (hsmul : ∀ (m : M) (r : R), v (MulOpposite.op r • m) = MulOpposite.op (f r) • v m)
    (g : RightModuleTensorProduct M f →ₗ[Sᵐᵒᵖ] N)
    (hg : ∀ m : M, g (RightModuleTensorProduct.tmul f m 1) = v m) :
    g = RightModuleTensorProduct.lift f v hadd hsmul := by
  refine RightModuleTensorProduct.ext fun m s ↦ ?_
  rw [RightModuleTensorProduct.lift_tmul, ← hg m, ← g.map_smul, ← (tmul f m).map_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]

/-- Functoriality of `RightModuleTensorProduct` along $\varphi : M_1 \to_R M_2$. -/
noncomputable def RightModuleTensorProduct.map {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (f : R →+* S) (φ : M₁ →ₗ[Rᵐᵒᵖ] M₂) :
    RightModuleTensorProduct M₁ f →ₗ[Sᵐᵒᵖ] RightModuleTensorProduct M₂ f :=
  RightModuleTensorProduct.lift f (fun m ↦ RightModuleTensorProduct.tmul f (φ m) 1)
    (fun m₁ m₂ ↦ by rw [map_add, RightModuleTensorProduct.add_tmul])
    (fun m r ↦ by
      rw [map_smul, RightModuleTensorProduct.smul_tmul, ← LinearMap.map_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, mul_one])

/-- Definitional unfolding of `RightModuleTensorProduct.map`. -/
theorem RightModuleTensorProduct.map_def {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (f : R →+* S) (φ : M₁ →ₗ[Rᵐᵒᵖ] M₂) :
    RightModuleTensorProduct.map f φ =
      RightModuleTensorProduct.lift f (fun m ↦ RightModuleTensorProduct.tmul f (φ m) 1)
        (fun m₁ m₂ ↦ by rw [map_add, RightModuleTensorProduct.add_tmul])
        (fun m r ↦ by
          rw [map_smul, RightModuleTensorProduct.smul_tmul, ← LinearMap.map_smul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, mul_one]) := rfl

/-- Action of `RightModuleTensorProduct.map` on a pure tensor `tmul f m s`. -/
@[simp, grind =] theorem RightModuleTensorProduct.map_tmul {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (f : R →+* S) (φ : M₁ →ₗ[Rᵐᵒᵖ] M₂) (m : M₁) (s : S) :
    RightModuleTensorProduct.map f φ (RightModuleTensorProduct.tmul f m s) =
      RightModuleTensorProduct.tmul f (φ m) s := by
  rw [RightModuleTensorProduct.map_def, RightModuleTensorProduct.lift_tmul, ← LinearMap.map_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]

/-- Base change of the identity right $R$-linear map along $f$ is the identity map. -/
@[simp, grind =] theorem RightModuleTensorProduct.map_id {M : Type*} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (f : R →+* S) :
    RightModuleTensorProduct.map f (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M) = LinearMap.id :=
  RightModuleTensorProduct.ext fun _ _ ↦ by simp

/-- Base change of right $R$-linear maps along $f$ preserves composition. -/
@[simp, grind =] theorem RightModuleTensorProduct.map_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    [AddCommGroup M₃] [Module Rᵐᵒᵖ M₃] (f : R →+* S) (ψ : M₂ →ₗ[Rᵐᵒᵖ] M₃) (φ : M₁ →ₗ[Rᵐᵒᵖ] M₂) :
    RightModuleTensorProduct.map f (ψ.comp φ) =
      (RightModuleTensorProduct.map f ψ).comp (RightModuleTensorProduct.map f φ) :=
  RightModuleTensorProduct.ext fun _ _ ↦ by simp

/-- Canonical right $S$-linear isomorphism $(R / I) \otimes_R S \simeq_S S / f(I) S$ along
$f : R \to+* S$ for any right ideal $I \le R_R$. -/
noncomputable def quotientTensorEquivQuotientSpan (f : R →+* S) (I : Submodule Rᵐᵒᵖ R) :
    RightModuleTensorProduct (R ⧸ I) f ≃ₗ[Sᵐᵒᵖ]
      (S ⧸ Submodule.span Sᵐᵒᵖ (f '' (I : Set R))) := by
  let J : Submodule Sᵐᵒᵖ S := Submodule.span Sᵐᵒᵖ (f '' (I : Set R))
  let invMap : (S ⧸ J) →ₗ[Sᵐᵒᵖ] RightModuleTensorProduct (R ⧸ I) f :=
    Submodule.liftQ J (RightModuleTensorProduct.tmul f (Submodule.Quotient.mk 1)) <| by
      rw [Submodule.span_le]; rintro _ ⟨r, hrI, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hbal := RightModuleTensorProduct.smul_tmul f (Submodule.Quotient.mk (p := I) 1) r 1
      rw [← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        one_mul, (Submodule.Quotient.mk_eq_zero I).mpr hrI, mul_one,
        RightModuleTensorProduct.zero_tmul] at hbal; exact hbal.symm
  let v : (R ⧸ I) → (S ⧸ J) := fun m ↦
    Quotient.liftOn' m (fun r : R ↦ Submodule.Quotient.mk (f r)) fun a b hab ↦
      (Submodule.Quotient.eq J).mpr <|
        map_sub f a b ▸ Submodule.subset_span ⟨a - b, (Submodule.quotientRel_def I).mp hab, rfl⟩
  have hv : ∀ r : R, v (Submodule.Quotient.mk r) = Submodule.Quotient.mk (f r) := fun _ ↦ rfl
  let fwdMap : RightModuleTensorProduct (R ⧸ I) f →ₗ[Sᵐᵒᵖ] (S ⧸ J) :=
    RightModuleTensorProduct.lift f v
      (fun m₁ m₂ ↦ by
        obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective I m₁
        obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective I m₂
        rw [← Submodule.Quotient.mk_add, hv, hv, hv, map_add, Submodule.Quotient.mk_add])
      (fun m r ↦ by
        obtain ⟨r₀, rfl⟩ := Submodule.Quotient.mk_surjective I m
        rw [← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          hv, hv, map_mul, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op])
  refine LinearEquiv.ofLinearMap fwdMap invMap (LinearMap.ext fun y ↦ ?_)
    (RightModuleTensorProduct.ext fun m s ↦ ?_)
  · obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective J y
    rw [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
      RightModuleTensorProduct.lift_tmul, hv, map_one, ← Submodule.Quotient.mk_smul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
  · obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I m
    rw [LinearMap.comp_apply, LinearMap.id_apply, RightModuleTensorProduct.lift_tmul, hv,
      ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Submodule.liftQ_apply]
    simpa only [← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      one_mul] using
      (RightModuleTensorProduct.smul_tmul f (Submodule.Quotient.mk (p := I) 1) r s).symm

/-- Inverse evaluation of `quotientTensorEquivQuotientSpan` on `Submodule.Quotient.mk s`. -/
@[simp, grind =] theorem quotientTensorEquivQuotientSpan_symm_mk (f : R →+* S)
    (I : Submodule Rᵐᵒᵖ R) (s : S) :
    (quotientTensorEquivQuotientSpan f I).symm (Submodule.Quotient.mk s) =
      RightModuleTensorProduct.tmul f (Submodule.Quotient.mk 1) s := rfl

/-- Forward evaluation of `quotientTensorEquivQuotientSpan` on a pure tensor. -/
@[simp, grind =] theorem quotientTensorEquivQuotientSpan_tmul (f : R →+* S) (I : Submodule Rᵐᵒᵖ R)
    (r : R) (s : S) :
    quotientTensorEquivQuotientSpan f I
      (RightModuleTensorProduct.tmul f (Submodule.Quotient.mk r) s) =
      Submodule.Quotient.mk (f r * s) := by
  apply (quotientTensorEquivQuotientSpan f I).symm.injective
  rw [LinearEquiv.symm_apply_apply, quotientTensorEquivQuotientSpan_symm_mk]
  simpa [← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop] using
    RightModuleTensorProduct.smul_tmul f (Submodule.Quotient.mk (p := I) 1) r s

/-- $(\mathbb{Z} / \bot) \otimes_{\mathbb{Z}} \mathbb{Z}$ along `RingHom.id ℤ` is nontrivial. -/
theorem nontrivial_rightModuleTensorProduct_int :
    Nontrivial (RightModuleTensorProduct (ℤ ⧸ (⊥ : Submodule ℤᵐᵒᵖ ℤ)) (RingHom.id ℤ)) := by
  have hspan : Submodule.span ℤᵐᵒᵖ (RingHom.id ℤ '' ((⊥ : Submodule ℤᵐᵒᵖ ℤ) : Set ℤ)) = ⊥ := by simp
  have : Nontrivial (ℤ ⧸ Submodule.span ℤᵐᵒᵖ
      (RingHom.id ℤ '' ((⊥ : Submodule ℤᵐᵒᵖ ℤ) : Set ℤ))) := by
    rw [hspan]
    exact (Submodule.Quotient.equiv ⊥ ⊥ (LinearEquiv.refl ℤᵐᵒᵖ ℤ) (by simp)).symm.nontrivial
  exact (quotientTensorEquivQuotientSpan (RingHom.id ℤ) (⊥ : Submodule ℤᵐᵒᵖ ℤ)).nontrivial
end RightModuleBaseChange

section SubringBaseChange
variable {R : Type*} [Ring R] [OreLocalization.OreSet R⁰]

/-- Canonical right $T$-linear isomorphism $(R / I) \otimes_R T \simeq_T T / (I T)$ along
`subringInclusion T hRT` for any right ideal $I \le R_R$ and intermediate subring $T \le Q(R)$. -/
noncomputable def quotientTensorSubringEquivQuotientMap (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) :
    RightModuleTensorProduct (R ⧸ I) (subringInclusion T hRT) ≃ₗ[Tᵐᵒᵖ]
      (T ⧸ mapSubringRightIdeal T hRT I) :=
  quotientTensorEquivQuotientSpan (subringInclusion T hRT) I

/-- Definitional unfolding of `quotientTensorSubringEquivQuotientMap`. -/
theorem quotientTensorSubringEquivQuotientMap_def (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) : quotientTensorSubringEquivQuotientMap T hRT I =
      quotientTensorEquivQuotientSpan (subringInclusion T hRT) I := rfl

/-- Inverse evaluation of `quotientTensorSubringEquivQuotientMap` on `Submodule.Quotient.mk t`. -/
@[simp, grind =] theorem quotientTensorSubringEquivQuotientMap_symm_mk
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) (t : T) :
    (quotientTensorSubringEquivQuotientMap T hRT I).symm (Submodule.Quotient.mk t) =
      RightModuleTensorProduct.tmul (subringInclusion T hRT) (Submodule.Quotient.mk 1) t := rfl

/-- Forward evaluation of `quotientTensorSubringEquivQuotientMap` on a pure tensor. -/
@[simp, grind =] theorem quotientTensorSubringEquivQuotientMap_tmul
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (I : Submodule Rᵐᵒᵖ R) (r : R) (t : T) :
    quotientTensorSubringEquivQuotientMap T hRT I
      (RightModuleTensorProduct.tmul (subringInclusion T hRT) (Submodule.Quotient.mk r) t) =
      Submodule.Quotient.mk (subringInclusion T hRT r * t) :=
  quotientTensorEquivQuotientSpan_tmul (subringInclusion T hRT) I r t
end SubringBaseChange
