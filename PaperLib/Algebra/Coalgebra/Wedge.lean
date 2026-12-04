module

public import PaperLib.Algebra.Coalgebra.LeftCoideal

import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Sweedler's Wedge Product for Coalgebras

Sweedler's wedge product `Coalgebra.wedge` on subspaces of a `K`-coalgebra `C` and its closure
`TauCeti.Subcoalgebra.wedge` on subcoalgebras, together with dual-functional and
convolution-annihilator characterizations (`mem_wedge_iff_forall_convMul_eq_zero`,
`wedge_eq_convCoannihilator_mul`, `convAnnihilator_wedge_eq_span_mul`), associativity,
monotonicity, and boundary laws (`⊥ ∧ ⊥ = ⊥`, `⊤ ∧ V = ⊤ = U ∧ ⊤`). Simple subcoalgebras, the
coradical, and Jacobson–coradical duality are built on top of this module in
`PaperLib.Algebra.Coalgebra.Coradical`.

## Main declarations

- `Coalgebra.wedge`, `Coalgebra.wedge_def`, `Coalgebra.mem_wedge_iff_forall_convMul_eq_zero`,
  `Coalgebra.wedge_eq_convCoannihilator_mul`, `Coalgebra.convAnnihilator_wedge_eq_span_mul`,
  `Coalgebra.wedge_assoc`, `Coalgebra.wedge_mono`, `Coalgebra.wedge_bot_bot`,
  `Coalgebra.wedge_top_left`, `Coalgebra.wedge_top_right`,
  `Coalgebra.convCoannihilator_ideal_mul`, `Coalgebra.le_wedge_of_subcoalgebra_left`,
  `Coalgebra.le_wedge_of_subcoalgebra_right`.
- `TauCeti.Subcoalgebra.wedge`, `TauCeti.Subcoalgebra.wedge_toSubmodule`,
  `TauCeti.Subcoalgebra.le_wedge_left`, `TauCeti.Subcoalgebra.le_wedge_right`,
  `TauCeti.Subcoalgebra.wedge_mono`, `TauCeti.Subcoalgebra.wedge_assoc`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v

section Wedge

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

private lemma tensor_eq_zero_of_forall_dual_mul_eq_zero {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (z : M ⊗[K] N)
    (hz : ∀ (α : Module.Dual K M) (β : Module.Dual K N),
      LinearMap.mul' K K (_root_.TensorProduct.map α β z) = 0) : z = 0 := by
  have hαβ : ∀ (α : Module.Dual K M) (β : Module.Dual K N),
      α ∘ₗ LinearMap.tensorComponent β =
        LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map α β :=
    fun _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  have hβα : ∀ (α : Module.Dual K M) (β : Module.Dual K N),
      β ∘ₗ LinearMap.tensorComponent α ∘ₗ (_root_.TensorProduct.comm K M N).toLinearMap =
        LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map α β :=
    fun _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp
  have hmem : z ∈ LinearMap.range
      (_root_.TensorProduct.mapIncl (⊥ : Submodule K M) (⊥ : Submodule K N)) := by
    rw [Submodule.mem_range_mapIncl_iff_forall_dual]
    exact ⟨fun β ↦ (Submodule.mem_bot K).mpr ((Module.forall_dual_apply_eq_zero_iff K _).mp
        fun α ↦ (LinearMap.congr_fun (hαβ α β) z).trans (hz α β)),
      fun α ↦ (Submodule.mem_bot K).mpr ((Module.forall_dual_apply_eq_zero_iff K _).mp
        fun β ↦ (LinearMap.congr_fun (hβα α β) z).trans (hz α β))⟩
  obtain ⟨w, rfl⟩ := hmem
  have hbotM : (⊥ : Submodule K M).subtype = 0 := by ext ⟨_, hx⟩; exact (Submodule.mem_bot K).mp hx
  rw [_root_.TensorProduct.mapIncl, hbotM, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]

/-- Sweedler's wedge product `U ∧ V = ker ((q_U ⊗ q_V) ∘ Δ)` of two subspaces `U, V ≤ C`. -/
def wedge (U V : Submodule K C) : Submodule K C :=
  LinearMap.ker (_root_.TensorProduct.map U.mkQ V.mkQ ∘ₗ Coalgebra.comul (R := K))

/-- Definitional unfolding of `Coalgebra.wedge`. -/
theorem wedge_def (U V : Submodule K C) :
    wedge U V =
      LinearMap.ker (_root_.TensorProduct.map U.mkQ V.mkQ ∘ₗ Coalgebra.comul (R := K)) := (rfl)

/-- Dual-functional characterization of Sweedler's wedge product: `c ∈ U ∧ V` iff `(f * g)(c) = 0`
for all `f ∈ U^⊥` and `g ∈ V^⊥`. -/
theorem mem_wedge_iff_forall_convMul_eq_zero {U V : Submodule K C} {c : C} :
    c ∈ wedge U V ↔
      ∀ f ∈ convAnnihilator (R := K) (U : Set C),
        ∀ g ∈ convAnnihilator (R := K) (V : Set C), (f * g).ofConv c = 0 := by
  rw [wedge_def, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro hc f hf g hg
    have hf' : U ≤ LinearMap.ker f.ofConv := fun x hx ↦
      LinearMap.mem_ker.mpr (mem_convAnnihilator.mp hf x hx)
    have hg' : V ≤ LinearMap.ker g.ofConv := fun x hx ↦
      LinearMap.mem_ker.mpr (mem_convAnnihilator.mp hg x hx)
    change LinearMap.mul' K K (_root_.TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul c)) = 0
    rw [← U.liftQ_mkQ f.ofConv hf', ← V.liftQ_mkQ g.ofConv hg', _root_.TensorProduct.map_comp,
      LinearMap.comp_apply, hc, map_zero, map_zero]
  · intro h
    refine tensor_eq_zero_of_forall_dual_mul_eq_zero _ fun α β ↦ ?_
    have hf : WithConv.toConv (α ∘ₗ U.mkQ) ∈ convAnnihilator (R := K) (U : Set C) :=
      mem_convAnnihilator.mpr fun x hx ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hx]
    have hg : WithConv.toConv (β ∘ₗ V.mkQ) ∈ convAnnihilator (R := K) (V : Set C) :=
      mem_convAnnihilator.mpr fun x hx ↦ by simp [(Submodule.Quotient.mk_eq_zero V).mpr hx]
    simpa [LinearMap.convMul_apply, _root_.TensorProduct.map_map] using h _ hf _ hg

/-- Orthogonal coannihilator characterization: `U ∧ V = (U^⊥ · V^⊥)^⊤`. -/
theorem wedge_eq_convCoannihilator_mul (U V : Submodule K C) :
    wedge U V =
      convCoannihilator
        {h : TauCeti.ConvolutionDual K C |
          ∃ f ∈ convAnnihilator (R := K) (U : Set C),
            ∃ g ∈ convAnnihilator (R := K) (V : Set C), h = f * g} := by
  ext c
  rw [mem_wedge_iff_forall_convMul_eq_zero, mem_convCoannihilator]
  exact ⟨fun h _ ⟨f, hf, g, hg, hrfl⟩ ↦ hrfl ▸ h f hf g hg,
    fun h f hf g hg ↦ h (f * g) ⟨f, hf, g, hg, rfl⟩⟩

/-- When `C` is finite-dimensional over `K`, `(U ∧ V)^⊥ = span_K (U^⊥ · V^⊥)`. -/
theorem convAnnihilator_wedge_eq_span_mul [FiniteDimensional K C] (U V : Submodule K C) :
    convAnnihilator (R := K) (wedge U V : Set C) =
      Submodule.span K
        {h : TauCeti.ConvolutionDual K C |
          ∃ f ∈ convAnnihilator (R := K) (U : Set C),
            ∃ g ∈ convAnnihilator (R := K) (V : Set C), h = f * g} := by
  rw [wedge_eq_convCoannihilator_mul, convAnnihilator_convCoannihilator_set_eq_span]

/-- Associativity of Sweedler's wedge product: `(U ∧ V) ∧ W = U ∧ (V ∧ W)`. -/
theorem wedge_assoc (U V W : Submodule K C) : wedge (wedge U V) W = wedge U (wedge V W) := by
  ext c
  have hL : c ∈ wedge (wedge U V) W ↔
      ∀ f ∈ convAnnihilator (R := K) (U : Set C),
        ∀ g ∈ convAnnihilator (R := K) (V : Set C),
          ∀ h ∈ convAnnihilator (R := K) (W : Set C), ((f * g) * h).ofConv c = 0 := by
    rw [mem_wedge_iff_forall_convMul_eq_zero]
    constructor
    · intro hc f hf g hg h hh
      have hx : leftComodEndOfDual h c ∈ wedge U V := by
        rw [← convCoannihilator_convAnnihilator_eq (wedge U V), mem_convCoannihilator]
        intro a ha
        exact (mul_apply_eq_eval_leftComodEndOfDual a h c).symm.trans (hc a ha h hh)
      exact (mul_apply_eq_eval_leftComodEndOfDual (f * g) h c).trans
        (mem_wedge_iff_forall_convMul_eq_zero.mp hx f hf g hg)
    · intro hc a ha h hh
      have hx : leftComodEndOfDual h c ∈ wedge U V := by
        rw [mem_wedge_iff_forall_convMul_eq_zero]
        intro f hf g hg
        exact (mul_apply_eq_eval_leftComodEndOfDual (f * g) h c).symm.trans (hc f hf g hg h hh)
      exact (mul_apply_eq_eval_leftComodEndOfDual a h c).trans (mem_convAnnihilator.mp ha _ hx)
  have hR : c ∈ wedge U (wedge V W) ↔
      ∀ f ∈ convAnnihilator (R := K) (U : Set C),
        ∀ g ∈ convAnnihilator (R := K) (V : Set C),
          ∀ h ∈ convAnnihilator (R := K) (W : Set C), (f * (g * h)).ofConv c = 0 := by
    rw [mem_wedge_iff_forall_convMul_eq_zero]
    constructor
    · intro hc f hf g hg h hh
      have hx : rightComodEndOfDual f c ∈ wedge V W := by
        rw [← convCoannihilator_convAnnihilator_eq (wedge V W), mem_convCoannihilator]
        intro b hb
        exact (mul_apply_eq_eval_rightComodEndOfDual f b c).symm.trans (hc f hf b hb)
      exact (mul_apply_eq_eval_rightComodEndOfDual f (g * h) c).trans
        (mem_wedge_iff_forall_convMul_eq_zero.mp hx g hg h hh)
    · intro hc f hf b hb
      have hx : rightComodEndOfDual f c ∈ wedge V W := by
        rw [mem_wedge_iff_forall_convMul_eq_zero]
        intro g hg h hh
        exact (mul_apply_eq_eval_rightComodEndOfDual f (g * h) c).symm.trans (hc f hf g hg h hh)
      exact (mul_apply_eq_eval_rightComodEndOfDual f b c).trans (mem_convAnnihilator.mp hb _ hx)
  rw [hL, hR]
  simp_rw [mul_assoc]

/-- Monotonicity of Sweedler's wedge product in both arguments. -/
@[gcongr] theorem wedge_mono {U₁ U₂ V₁ V₂ : Submodule K C} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    wedge U₁ V₁ ≤ wedge U₂ V₂ := fun _ hc ↦ by
  rw [mem_wedge_iff_forall_convMul_eq_zero] at hc ⊢
  exact fun f hf g hg ↦ hc f (convAnnihilator_anti hU hf) g (convAnnihilator_anti hV hg)

/-- The wedge product of `⊥` with `⊥` is `⊥`. -/
@[simp] theorem wedge_bot_bot : wedge (⊥ : Submodule K C) (⊥ : Submodule K C) = ⊥ := by
  refine eq_bot_iff.mpr fun c hc ↦ (Submodule.mem_bot K).mpr ?_
  rw [mem_wedge_iff_forall_convMul_eq_zero] at hc
  apply (Module.forall_dual_apply_eq_zero_iff K c).mp
  intro f
  have hbot : ∀ g : TauCeti.ConvolutionDual K C,
      g ∈ convAnnihilator (R := K) ((⊥ : Submodule K C) : Set C) := fun g ↦
    mem_convAnnihilator.mpr fun x hx ↦ by
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx, map_zero]
  simpa using hc (WithConv.toConv f) (hbot _) 1 (hbot _)

/-- The wedge product of `⊤` with any subspace `V` is `⊤`. -/
@[simp] theorem wedge_top_left (V : Submodule K C) : wedge (⊤ : Submodule K C) V = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ mem_wedge_iff_forall_convMul_eq_zero.mpr fun f hf _ _ ↦ ?_
  have hf0 : f = 0 := WithConv.ext <| LinearMap.ext fun x ↦ mem_convAnnihilator.mp hf x trivial
  simp [hf0]

/-- The wedge product of any subspace `U` with `⊤` is `⊤`. -/
@[simp] theorem wedge_top_right (U : Submodule K C) : wedge U (⊤ : Submodule K C) = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ mem_wedge_iff_forall_convMul_eq_zero.mpr fun _ _ g hg ↦ ?_
  have hg0 : g = 0 := WithConv.ext <| LinearMap.ext fun x ↦ mem_convAnnihilator.mp hg x trivial
  simp [hg0]

private lemma isTwoSided_mul_ideal {R : Type*} [Ring R] (I J : Ideal R)
    [J.IsTwoSided] : (I * J).IsTwoSided where
  mul_mem_of_left {x} b hx := by
    refine Submodule.mul_induction_on hx (fun a ha c hc ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [mul_assoc]; exact Ideal.mul_mem_mul ha (J.mul_mem_right b hc)
    · rw [add_mul]; exact (I * J).add_mem hu hv

/-- The primal annihilator of an ideal product `I * J` in `C*` equals the primal annihilator of
the set of pointwise products `f * g` with `f ∈ I` and `g ∈ J`. -/
theorem convCoannihilator_ideal_mul (I J : Ideal (TauCeti.ConvolutionDual K C)) :
    convCoannihilator ((I * J : Ideal (TauCeti.ConvolutionDual K C)) :
        Set (TauCeti.ConvolutionDual K C)) =
      convCoannihilator {h : TauCeti.ConvolutionDual K C | ∃ f ∈ I, ∃ g ∈ J, h = f * g} := by
  ext c
  simp only [mem_convCoannihilator, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro hc _ ⟨f, hf, g, hg, rfl⟩
    exact hc (f * g) (Ideal.mul_mem_mul hf hg)
  · intro hc h hh
    refine Submodule.mul_induction_on hh (fun a ha b hb ↦ hc (a * b) ⟨a, ha, b, hb, rfl⟩)
      (fun u v hu hv ↦ by simp [hu, hv])

/-- If `D` is a subcoalgebra, then `D ≤ wedge D V` for every subspace `V`. -/
theorem le_wedge_of_subcoalgebra_left (D : TauCeti.Subcoalgebra K C) (V : Submodule K C) :
    D.toSubmodule ≤ wedge D.toSubmodule V := fun c hc ↦
  mem_wedge_iff_forall_convMul_eq_zero.mpr fun _ hf g _ ↦
    TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp
      (D.convAnnihilatorIdeal.mul_mem_right g
        (TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mpr (mem_convAnnihilator.mp hf))) c hc

/-- If `E` is a subcoalgebra, then `E ≤ wedge U E` for every subspace `U`. -/
theorem le_wedge_of_subcoalgebra_right (U : Submodule K C) (E : TauCeti.Subcoalgebra K C) :
    E.toSubmodule ≤ wedge U E.toSubmodule := fun c hc ↦
  mem_wedge_iff_forall_convMul_eq_zero.mpr fun f _ _ hg ↦
    TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp
      (E.convAnnihilatorIdeal.mul_mem_left f
        (TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mpr (mem_convAnnihilator.mp hg))) c hc

end Wedge

end Coalgebra

namespace TauCeti.Subcoalgebra

universe u v

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- Sweedler's wedge product of two subcoalgebras `D, E : TauCeti.Subcoalgebra K C`, bundled as a
subcoalgebra with underlying submodule `Coalgebra.wedge D.toSubmodule E.toSubmodule`. -/
noncomputable def wedge (D E : Subcoalgebra K C) : Subcoalgebra K C where
  carrier := Coalgebra.wedge D.toSubmodule E.toSubmodule
  comul_mem' {c} hc := by
    have _ : (D.convAnnihilatorIdeal * E.convAnnihilatorIdeal).IsTwoSided :=
      Coalgebra.isTwoSided_mul_ideal D.convAnnihilatorIdeal E.convAnnihilatorIdeal
    let W :=
      Coalgebra.subcoalgebraOfTwoSidedIdeal (D.convAnnihilatorIdeal * E.convAnnihilatorIdeal)
    have heq : Coalgebra.wedge D.toSubmodule E.toSubmodule = W.toSubmodule := by
      rw [Coalgebra.wedge_eq_convCoannihilator_mul,
        Coalgebra.toSubmodule_subcoalgebraOfTwoSidedIdeal, Coalgebra.convCoannihilator_ideal_mul]
      congr 1; ext h
      simp only [Set.mem_ofPred_eq, Coalgebra.mem_convAnnihilator, SetLike.mem_coe,
        mem_toSubmodule, mem_convAnnihilatorIdeal]
    have hc' : c ∈ W := by rw [← mem_toSubmodule, ← heq]; exact hc
    have hmem : Coalgebra.comul (R := K) c ∈
        LinearMap.range (_root_.TensorProduct.map W.toSubmodule.subtype W.toSubmodule.subtype) :=
      W.comul_mem hc'
    rwa [heq]

/-- The underlying submodule of `D.wedge E` is `Coalgebra.wedge D.toSubmodule E.toSubmodule`. -/
@[simp, grind =] theorem wedge_toSubmodule (D E : Subcoalgebra K C) :
    (D.wedge E).toSubmodule = Coalgebra.wedge D.toSubmodule E.toSubmodule := (rfl)

/-- Every subcoalgebra `D` satisfies `D ≤ D.wedge E`. -/
theorem le_wedge_left (D E : Subcoalgebra K C) : D ≤ D.wedge E :=
  Coalgebra.le_wedge_of_subcoalgebra_left D E.toSubmodule

/-- Every subcoalgebra `E` satisfies `E ≤ D.wedge E`. -/
theorem le_wedge_right (D E : Subcoalgebra K C) : E ≤ D.wedge E :=
  Coalgebra.le_wedge_of_subcoalgebra_right D.toSubmodule E

/-- Monotonicity of `TauCeti.Subcoalgebra.wedge`. -/
@[gcongr] theorem wedge_mono {D₁ D₂ E₁ E₂ : Subcoalgebra K C} (hD : D₁ ≤ D₂) (hE : E₁ ≤ E₂) :
    D₁.wedge E₁ ≤ D₂.wedge E₂ :=
  Coalgebra.wedge_mono hD hE

/-- Associativity of `TauCeti.Subcoalgebra.wedge`. -/
theorem wedge_assoc (D E F : Subcoalgebra K C) : (D.wedge E).wedge F = D.wedge (E.wedge F) := by
  ext c; rw [← mem_toSubmodule, ← mem_toSubmodule, wedge_toSubmodule, wedge_toSubmodule,
    wedge_toSubmodule, wedge_toSubmodule, Coalgebra.wedge_assoc]

end TauCeti.Subcoalgebra
