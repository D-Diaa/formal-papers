module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.Basic

/-!
# Abstract Birman--Schwinger Variational Minimax Theory

Courant--Fischer--Weyl minimax values `LinearPMap.pencilMinimax` (`μ_n(γ)`) for the
Birman--Schwinger operator pencil `L_γ = A - γ⁻¹ S²`, index and parameter monotonicity, Lipschitz
continuity on `(0, ∞)`, gap lower bounds, and small- and large-coupling asymptotics.

## Main declarations

* `LinearPMap.pencilSubspaceRayleighInf`, `LinearPMap.pencilMinimax`,
  `LinearPMap.pencilMinimax_zero`
* `LinearPMap.pencilMinimax_mono_index`, `LinearPMap.pencilMinimax_mono_param`,
  `LinearPMap.abs_pencilMinimax_sub_le`, `LinearPMap.continuousOn_pencilMinimax`,
  `LinearPMap.le_pencilMinimax_of_gap`, `LinearPMap.le_pencilMinimax_of_lt_finrank`,
  `LinearPMap.le_pencilMinimax_zero_of_gap`, `LinearPMap.tendsto_pencilMinimax_zero_atBot`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section VariationalMinimax

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **subspace Rayleigh infimum** of an unbounded operator `P : H →ₗ.[ℝ] H` on a real subspace
`K : Submodule ℝ H`: `sInf {⟪x, P x⟫_ℝ | x ∈ P.domain, (x : H) ∈ K, ‖x‖ = 1}`. -/
def pencilSubspaceRayleighInf (P : H →ₗ.[ℝ] H) (K : Submodule ℝ H) : ℝ :=
  sInf {r : ℝ | ∃ x : P.domain, (x : H) ∈ K ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), P x⟫_ℝ}

/-- Definitional unfolding of `LinearPMap.pencilSubspaceRayleighInf`. -/
theorem pencilSubspaceRayleighInf_def (P : H →ₗ.[ℝ] H) (K : Submodule ℝ H) :
    pencilSubspaceRayleighInf P K =
      sInf {r : ℝ | ∃ x : P.domain, (x : H) ∈ K ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), P x⟫_ℝ} := (rfl)

/-- The 0-indexed **Courant--Fischer--Weyl minimax value** `μ_n(γ)` of
`birmanSchwingerPencil A S γ`:
`sSup {pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) Vᗮ | dim V ≤ n}`. -/
def pencilMinimax (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (n : ℕ) (γ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
    Module.finrank ℝ V ≤ n ∧ r = pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) Vᗮ}

/-- Definitional unfolding of `LinearPMap.pencilMinimax`. -/
theorem pencilMinimax_def (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (n : ℕ) (γ : ℝ) :
    pencilMinimax A S n γ = sSup {r : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
      Module.finrank ℝ V ≤ n ∧
      r = pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) Vᗮ} := (rfl)

lemma nonempty_pencilMinimaxSet (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (n : ℕ) (γ : ℝ) :
    {r : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
      r = pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) Vᗮ}.Nonempty :=
  ⟨pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) (⊥ : Submodule ℝ H)ᗮ,
    ⊥, inferInstance, by simp, rfl⟩

/-- At `n = 0`, `pencilMinimax A S 0 γ` equals the global unit-sphere Rayleigh infimum on
`A.domain`. -/
@[simp]
theorem pencilMinimax_zero (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (γ : ℝ) :
    pencilMinimax A S 0 γ = pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) ⊤ := by
  rw [pencilMinimax_def, show {r : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧
      Module.finrank ℝ V ≤ 0 ∧
      r = pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) Vᗮ} =
      {pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) ⊤} by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨V, hV, hdim, hr⟩ ↦ ?_, fun hr ↦ ⟨⊥, inferInstance, by simp, by simpa using hr⟩⟩
    have := hV
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    simpa [hbot] using hr, csSup_singleton]

/-- Lower bound for the subspace Rayleigh quotient set of `birmanSchwingerPencil A S γ`. -/
lemma bddBelow_pencilRayleighSet_of_gap {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    (S : H →L[ℝ] H) (γ : ℝ) (K : Submodule ℝ H) :
    BddBelow {r : ℝ | ∃ x : (birmanSchwingerPencil A S γ).domain,
      (x : H) ∈ K ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ} := by
  refine ⟨ε - |γ⁻¹| * ‖S.comp S‖, ?_⟩
  rintro r ⟨x, -, hx1, rfl⟩
  let xA : A.domain := ⟨x, x.2⟩
  have hSS : |⟪(x : H), S (S x)⟫_ℝ| ≤ ‖S.comp S‖ := by
    calc |⟪(x : H), S (S x)⟫_ℝ| = ‖⟪(x : H), (S.comp S) x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
      _ = ‖S.comp S‖ := by rw [hx1]; ring
  rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
  have hg : ε ≤ ⟪(x : H), A xA⟫_ℝ := by simpa [xA, hx1] using hA_gap xA
  have hbd : γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤ |γ⁻¹| * ‖S.comp S‖ := by
    calc γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤ |γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ| := le_abs_self _
      _ = |γ⁻¹| * |⟪(x : H), S (S x)⟫_ℝ| := abs_mul _ _
      _ ≤ |γ⁻¹| * ‖S.comp S‖ := by gcongr
  change ε - |γ⁻¹| * ‖S.comp S‖ ≤ ⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ
  linarith

/-- Dimension-counting existence of a unit vector in `W ∩ Vᗮ` lying in `A.domain`. -/
lemma exists_mem_domain_orthogonal_unit_of_lt {A : H →ₗ.[ℝ] H}
    {W : Submodule ℝ H} [FiniteDimensional ℝ W] {V : Submodule ℝ H} [FiniteDimensional ℝ V]
    (hWV : Module.finrank ℝ V < Module.finrank ℝ W)
    (hW_dom : ∀ y ∈ W, y ∈ A.domain) :
    ∃ x : A.domain, (x : H) ∈ W ∧ (x : H) ∈ Vᗮ ∧ ‖(x : H)‖ = 1 := by
  let b := Module.finBasis ℝ V
  let φ : W →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    { toFun := fun w i ↦ ⟪(b i : H), (w : H)⟫_ℝ
      map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ real_inner_smul_right _ _ _ }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ V :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hne : LinearMap.ker φ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨w, hw_ker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwH0 : (w : H) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  let u : H := ‖(w : H)‖⁻¹ • (w : H)
  have huW : u ∈ W := W.smul_mem _ w.2
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwH0)]
  have hwV : (w : H) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv_eq : (⟨v, hv⟩ : V) = ∑ i, b.repr ⟨v, hv⟩ i • b i := (b.sum_repr ⟨v, hv⟩).symm
    have hvH : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : H) := by
      calc v = ((⟨v, hv⟩ : V) : H) := rfl
        _ = ((∑ i, b.repr ⟨v, hv⟩ i • b i : V) : H) := congrArg Subtype.val hv_eq
        _ = ∑ i, b.repr ⟨v, hv⟩ i • (b i : H) := by push_cast; rfl
    rw [hvH, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, show ⟪(b i : H), (w : H)⟫_ℝ = 0 from congrFun hw_ker i, mul_zero]
  exact ⟨⟨u, hW_dom u huW⟩, huW, Vᗮ.smul_mem _ hwV, hu1⟩

/-- Upper bound for the minimax set of `birmanSchwingerPencil A S γ`. -/
lemma bddAbove_pencilMinimaxSet {A : H →ₗ.[ℝ] H} {Ainv : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) (n : ℕ) (γ : ℝ) :
    BddAbove {r : ℝ | ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
      r = pencilSubspaceRayleighInf (birmanSchwingerPencil A S γ) Vᗮ} := by
  have hinj : Function.Injective Ainv := fun u v huv ↦ by
    have h1 := hAinv_right u
    have h2 := hAinv_right v
    have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
    rw [heq] at h1
    exact h1.symm.trans h2
  by_cases hfd : FiniteDimensional ℝ H
  · have hdom_top : A.domain = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hsurj : Function.Surjective Ainv := LinearMap.injective_iff_surjective.mp hinj
      obtain ⟨y, rfl⟩ := hsurj x
      exact hAinv_mem y
    let Llin : H →ₗ[ℝ] H :=
      { toFun := fun x ↦ birmanSchwingerPencil A S γ ⟨x, hdom_top ▸ Submodule.mem_top⟩
        map_add' := fun x y ↦
          (birmanSchwingerPencil A S γ).map_add
            ⟨x, hdom_top ▸ Submodule.mem_top⟩ ⟨y, hdom_top ▸ Submodule.mem_top⟩
        map_smul' := fun c x ↦
          (birmanSchwingerPencil A S γ).map_smul c ⟨x, hdom_top ▸ Submodule.mem_top⟩ }
    let Lclm : H →L[ℝ] H := Llin.toContinuousLinearMap
    refine ⟨‖Lclm‖, ?_⟩
    rintro r ⟨V, -, -, rfl⟩
    rw [pencilSubspaceRayleighInf_def]
    set S_V := {r : ℝ | ∃ x : (birmanSchwingerPencil A S γ).domain,
      (x : H) ∈ Vᗮ ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ}
    by_cases hne : S_V.Nonempty
    · obtain ⟨r₀, x, hxV, hx1, rfl⟩ := hne
      have hbd : BddBelow S_V := by
        refine ⟨-‖Lclm‖, ?_⟩
        rintro _ ⟨z, -, hz1, rfl⟩
        have hz_eq : birmanSchwingerPencil A S γ z = Lclm (z : H) := rfl
        rw [hz_eq]
        have hcs : |⟪(z : H), Lclm (z : H)⟫_ℝ| ≤ ‖Lclm‖ := by
          calc |⟪(z : H), Lclm (z : H)⟫_ℝ| = ‖⟪(z : H), Lclm (z : H)⟫_ℝ‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖(z : H)‖ * ‖Lclm (z : H)‖ := norm_inner_le_norm _ _
            _ ≤ ‖(z : H)‖ * (‖Lclm‖ * ‖(z : H)‖) := by gcongr; exact Lclm.le_opNorm _
            _ = ‖Lclm‖ := by rw [hz1]; ring
        linarith [(abs_le.mp hcs).1]
      refine (csInf_le hbd ⟨x, hxV, hx1, rfl⟩).trans ?_
      have hx_eq : birmanSchwingerPencil A S γ x = Lclm (x : H) := rfl
      rw [hx_eq]
      calc ⟪(x : H), Lclm (x : H)⟫_ℝ ≤ ‖(x : H)‖ * ‖Lclm (x : H)‖ := real_inner_le_norm _ _
        _ ≤ ‖(x : H)‖ * (‖Lclm‖ * ‖(x : H)‖) := by gcongr; exact Lclm.le_opNorm _
        _ = ‖Lclm‖ := by rw [hx1]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      exact norm_nonneg Lclm
  · have hex_fin : ∀ k : ℕ, ∃ v : Fin k → H, LinearIndependent ℝ v := by
      intro k; induction k with
      | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        have hsp_ne_top : Submodule.span ℝ (Set.range v) ≠ ⊤ := fun htop ↦ hfd <| by
          have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
            FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
          have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ this
          exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := H))
        have hlt : Submodule.span ℝ (Set.range v) < ⊤ := lt_top_iff_ne_top.mpr hsp_ne_top
        obtain ⟨u, _, hu⟩ := IsConcreteLE.exists_of_lt hlt
        exact ⟨Fin.cons u v, linearIndependent_finCons.mpr ⟨hv, hu⟩⟩
    obtain ⟨v₀, hv₀⟩ := hex_fin (n + 1)
    let w : Fin (n + 1) → H := fun i ↦ Ainv (v₀ i)
    have hw_li : LinearIndependent ℝ w := hv₀.map' Ainv.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    let W : Submodule ℝ H := Submodule.span ℝ (Set.range w)
    have hW_fd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
    have hW_dim : Module.finrank ℝ W = n + 1 := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have hW_dom : ∀ y ∈ W, y ∈ A.domain := by
      intro y hy
      refine Submodule.span_induction (fun z hz ↦ ?_) A.domain.zero_mem
        (fun _ _ _ _ h1 h2 ↦ A.domain.add_mem h1 h2)
        (fun c _ _ h1 ↦ A.domain.smul_mem c h1) hy
      obtain ⟨i, rfl⟩ := hz
      exact hAinv_mem (v₀ i)
    let L_W : W →ₗ[ℝ] H :=
      { toFun := fun y ↦ birmanSchwingerPencil A S γ ⟨y.1, hW_dom y.1 y.2⟩
        map_add' := fun x y ↦
          (birmanSchwingerPencil A S γ).map_add ⟨x.1, hW_dom x.1 x.2⟩ ⟨y.1, hW_dom y.1 y.2⟩
        map_smul' := fun c x ↦
          (birmanSchwingerPencil A S γ).map_smul c ⟨x.1, hW_dom x.1 x.2⟩ }
    let L_W_clm : W →L[ℝ] H := L_W.toContinuousLinearMap
    refine ⟨‖L_W_clm‖, ?_⟩
    rintro r ⟨V, hV_fd, hV_dim, rfl⟩
    have := hV_fd
    obtain ⟨x, hxW, hxV, hx1⟩ := exists_mem_domain_orthogonal_unit_of_lt
      (A := A) (W := W) (V := V) (by omega) hW_dom
    let S_V := {r : ℝ | ∃ z : (birmanSchwingerPencil A S γ).domain,
      (z : H) ∈ Vᗮ ∧ ‖(z : H)‖ = 1 ∧ r = ⟪(z : H), birmanSchwingerPencil A S γ z⟫_ℝ}
    by_cases hbd : BddBelow S_V
    · let xL : (birmanSchwingerPencil A S γ).domain := ⟨x.1, x.2⟩
      refine (csInf_le hbd ⟨xL, hxV, hx1, rfl⟩).trans ?_
      let yW : W := ⟨x.1, hxW⟩
      have hval : birmanSchwingerPencil A S γ xL = L_W_clm yW := rfl
      rw [hval]
      have hyW1 : ‖yW‖ = 1 := hx1
      calc ⟪(xL : H), L_W_clm yW⟫_ℝ ≤ ‖(xL : H)‖ * ‖L_W_clm yW‖ := real_inner_le_norm _ _
        _ ≤ ‖(xL : H)‖ * (‖L_W_clm‖ * ‖yW‖) := by gcongr; exact L_W_clm.le_opNorm yW
        _ = ‖L_W_clm‖ := by change ‖(x : H)‖ * (‖L_W_clm‖ * ‖yW‖) = _; rw [hx1, hyW1]; ring
    · rw [pencilSubspaceRayleighInf_def, Real.sInf_of_not_bddBelow hbd]
      exact norm_nonneg L_W_clm

/-- **Index monotonicity of `pencilMinimax`**: `n ≤ m → μ_n(γ) ≤ μ_m(γ)`. -/
theorem pencilMinimax_mono_index {A : H →ₗ.[ℝ] H} {Ainv : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) (γ : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    pencilMinimax A S n γ ≤ pencilMinimax A S m γ :=
  csSup_le_csSup (bddAbove_pencilMinimaxSet hAinv_mem hAinv_right S m γ)
    (nonempty_pencilMinimaxSet A S n γ) fun _ ⟨V, hV, hdim, hr⟩ ↦ ⟨V, hV, hdim.trans hnm, hr⟩

/-- **Parameter monotonicity of `pencilMinimax`**: for `0 < γ₁ ≤ γ₂`, `μ_n(γ₁) ≤ μ_n(γ₂)`. -/
theorem pencilMinimax_mono_param [CompleteSpace H] {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (n : ℕ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    pencilMinimax A S n γ₁ ≤ pencilMinimax A S n γ₂ := by
  have hS_sym : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v
  refine csSup_le (nonempty_pencilMinimaxSet A S n γ₁) fun _ ⟨V, hV, hdim, hr⟩ ↦ ?_
  rw [hr]
  refine le_trans ?_ (le_csSup (bddAbove_pencilMinimaxSet hAinv_mem hAinv_right S n γ₂)
    ⟨V, hV, hdim, rfl⟩)
  rw [pencilSubspaceRayleighInf_def, pencilSubspaceRayleighInf_def]
  set S₁ := {r : ℝ | ∃ x : (birmanSchwingerPencil A S γ₁).domain,
    (x : H) ∈ Vᗮ ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), birmanSchwingerPencil A S γ₁ x⟫_ℝ}
  set S₂ := {r : ℝ | ∃ x : (birmanSchwingerPencil A S γ₂).domain,
    (x : H) ∈ Vᗮ ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), birmanSchwingerPencil A S γ₂ x⟫_ℝ}
  by_cases hne : S₂.Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨x, hxV, hx1, rfl⟩
    let x₁ : (birmanSchwingerPencil A S γ₁).domain := ⟨x.1, x.2⟩
    refine (csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S γ₁ Vᗮ)
      ⟨x₁, hxV, hx1, rfl⟩).trans ?_
    rw [birmanSchwingerPencil_apply, birmanSchwingerPencil_apply,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hSS_nonneg : 0 ≤ ⟪(x : H), S (S x)⟫_ℝ := by
      rw [← hS_sym (x : H) (S x), real_inner_self_eq_norm_sq]; positivity
    have hinv_le : γ₂⁻¹ ≤ γ₁⁻¹ := inv_anti₀ hγ₁ hγ
    have hmul : γ₂⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤ γ₁⁻¹ * ⟪(x : H), S (S x)⟫_ℝ :=
      mul_le_mul_of_nonneg_right hinv_le hSS_nonneg
    change ⟪(x : H), A ⟨x, x.2⟩⟫_ℝ - γ₁⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤
      ⟪(x : H), A ⟨x, x.2⟩⟫_ℝ - γ₂⁻¹ * ⟪(x : H), S (S x)⟫_ℝ
    linarith
  · have hne₁ : ¬ S₁.Nonempty := fun ⟨_, x, hxV, hx1, _⟩ ↦
      hne ⟨_, ⟨x.1, x.2⟩, hxV, hx1, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne,
      Real.sInf_empty]

/-- **Inverse-parameter Lipschitz bound for `pencilMinimax`**:
`|μ_n(γ) - μ_n(β)| ≤ |γ⁻¹ - β⁻¹| * ‖S.comp S‖`. -/
theorem abs_pencilMinimax_sub_le {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) (n : ℕ) (γ β : ℝ) :
    |pencilMinimax A S n γ - pencilMinimax A S n β| ≤ |γ⁻¹ - β⁻¹| * ‖S.comp S‖ := by
  have hhalf : ∀ p q : ℝ,
      pencilMinimax A S n p - pencilMinimax A S n q ≤ |p⁻¹ - q⁻¹| * ‖S.comp S‖ := by
    intro p q
    rw [sub_le_iff_le_add']
    refine csSup_le (nonempty_pencilMinimaxSet A S n p) fun _ ⟨V, hV, hdim, hr⟩ ↦ ?_
    rw [hr]
    have hV_le : pencilSubspaceRayleighInf (birmanSchwingerPencil A S p) Vᗮ ≤
        pencilSubspaceRayleighInf (birmanSchwingerPencil A S q) Vᗮ +
          |p⁻¹ - q⁻¹| * ‖S.comp S‖ := by
      rw [pencilSubspaceRayleighInf_def, pencilSubspaceRayleighInf_def]
      set Sp := {r : ℝ | ∃ x : (birmanSchwingerPencil A S p).domain,
        (x : H) ∈ Vᗮ ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), birmanSchwingerPencil A S p x⟫_ℝ}
      set Sq := {r : ℝ | ∃ x : (birmanSchwingerPencil A S q).domain,
        (x : H) ∈ Vᗮ ∧ ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), birmanSchwingerPencil A S q x⟫_ℝ}
      by_cases hne : Sq.Nonempty
      · rw [← sub_le_iff_le_add]
        refine le_csInf hne ?_
        rintro _ ⟨x, hxV, hx1, rfl⟩
        let xp : (birmanSchwingerPencil A S p).domain := ⟨x.1, x.2⟩
        have hlo := csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S p Vᗮ) ⟨xp, hxV, hx1, rfl⟩
        have hSS : |⟪(x : H), S (S x)⟫_ℝ| ≤ ‖S.comp S‖ := by
          calc |⟪(x : H), S (S x)⟫_ℝ| = ‖⟪(x : H), (S.comp S) x⟫_ℝ‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := norm_inner_le_norm _ _
            _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
            _ = ‖S.comp S‖ := by rw [hx1]; ring
        have hdiff : ⟪(xp : H), birmanSchwingerPencil A S p xp⟫_ℝ -
            ⟪(x : H), birmanSchwingerPencil A S q x⟫_ℝ ≤ |p⁻¹ - q⁻¹| * ‖S.comp S‖ := by
          rw [birmanSchwingerPencil_apply, birmanSchwingerPencil_apply,
            inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
          change (⟪(x : H), A ⟨x, x.2⟩⟫_ℝ - p⁻¹ * ⟪(x : H), S (S x)⟫_ℝ) -
            (⟪(x : H), A ⟨x, x.2⟩⟫_ℝ - q⁻¹ * ⟪(x : H), S (S x)⟫_ℝ) ≤ _
          have heq : (⟪(x : H), A ⟨x, x.2⟩⟫_ℝ - p⁻¹ * ⟪(x : H), S (S x)⟫_ℝ) -
              (⟪(x : H), A ⟨x, x.2⟩⟫_ℝ - q⁻¹ * ⟪(x : H), S (S x)⟫_ℝ) =
              -(p⁻¹ - q⁻¹) * ⟪(x : H), S (S x)⟫_ℝ := by ring
          rw [heq]
          calc -(p⁻¹ - q⁻¹) * ⟪(x : H), S (S x)⟫_ℝ
              ≤ |-(p⁻¹ - q⁻¹) * ⟪(x : H), S (S x)⟫_ℝ| := le_abs_self _
            _ = |p⁻¹ - q⁻¹| * |⟪(x : H), S (S x)⟫_ℝ| := by rw [abs_mul, abs_neg]
            _ ≤ |p⁻¹ - q⁻¹| * ‖S.comp S‖ := by gcongr
        linarith
      · have hnep : ¬ Sp.Nonempty := fun ⟨_, x, hxV, hx1, _⟩ ↦
          hne ⟨_, ⟨x.1, x.2⟩, hxV, hx1, rfl⟩
        rw [Set.not_nonempty_iff_eq_empty.mp hnep, Set.not_nonempty_iff_eq_empty.mp hne,
          Real.sInf_empty]
        positivity
    exact hV_le.trans (add_le_add_left
      (le_csSup (bddAbove_pencilMinimaxSet hAinv_mem hAinv_right S n q) ⟨V, hV, hdim, rfl⟩) _)
  rw [abs_sub_le_iff]
  exact ⟨hhalf γ β, by rw [abs_sub_comm]; exact hhalf β γ⟩

/-- **Continuity of `γ ↦ pencilMinimax A S n γ` on `(0, ∞)`**. -/
theorem continuousOn_pencilMinimax {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) (n : ℕ) :
    ContinuousOn (pencilMinimax A S n) (Set.Ioi 0) := by
  intro γ₀ hγ₀
  have hinv_cont : ContinuousAt Inv.inv γ₀ := continuousAt_inv₀ (Set.mem_Ioi.mp hγ₀).ne'
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  have hpos : 0 < δ / (‖S.comp S‖ + 1) := div_pos hδ (by positivity)
  have hev := hinv_cont.eventually (Metric.ball_mem_nhds γ₀⁻¹ hpos)
  filter_upwards [eventually_nhdsWithin_of_forall (fun _ _ ↦ trivial),
    nhdsWithin_le_nhds hev] with γ _ hγ
  rw [Real.dist_eq] at hγ ⊢
  calc |pencilMinimax A S n γ - pencilMinimax A S n γ₀|
      ≤ |γ⁻¹ - γ₀⁻¹| * ‖S.comp S‖ :=
        abs_pencilMinimax_sub_le hA_gap hAinv_mem hAinv_right S n γ γ₀
    _ ≤ |γ⁻¹ - γ₀⁻¹| * (‖S.comp S‖ + 1) := by gcongr; linarith
    _ < (δ / (‖S.comp S‖ + 1)) * (‖S.comp S‖ + 1) := by gcongr
    _ = δ := div_mul_cancel₀ δ (by positivity)

private lemma gap_sub_le_pencilRayleigh_of_norm_eq_one {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    (S : H →L[ℝ] H) {γ : ℝ} (hγ : 0 < γ)
    {x : (birmanSchwingerPencil A S γ).domain} (hx1 : ‖(x : H)‖ = 1) :
    ε - γ⁻¹ * ‖S.comp S‖ ≤ ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ := by
  let xA : A.domain := ⟨x.1, x.2⟩
  have hg : ε ≤ ⟪(x : H), A xA⟫_ℝ := by simpa [xA, hx1] using hA_gap xA
  have hSS : ⟪(x : H), S (S x)⟫_ℝ ≤ ‖S.comp S‖ := by
    calc ⟪(x : H), S (S x)⟫_ℝ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := real_inner_le_norm _ _
      _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
      _ = ‖S.comp S‖ := by rw [hx1]; ring
  rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
  have hmul : γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤ γ⁻¹ * ‖S.comp S‖ :=
    mul_le_mul_of_nonneg_left hSS (inv_nonneg.mpr hγ.le)
  change ε - γ⁻¹ * ‖S.comp S‖ ≤ ⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ
  linarith

/-- **Gap lower bound for `pencilMinimax`** on infinite-dimensional `H` (for all `n : ℕ`):
`ε - γ⁻¹ * ‖S.comp S‖ ≤ μ_n(γ)` for `0 < γ`. -/
theorem le_pencilMinimax_of_gap (hH : ¬ FiniteDimensional ℝ H) {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ε - γ⁻¹ * ‖S.comp S‖ ≤ pencilMinimax A S n γ := by
  have : Nontrivial H := by
    by_contra hsub
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
    exact hH inferInstance
  have hinj : Function.Injective Ainv := fun u v huv ↦ by
    have h1 := hAinv_right u; have h2 := hAinv_right v
    have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
    rw [heq] at h1; exact h1.symm.trans h2
  obtain ⟨y, hy0⟩ := exists_ne (0 : H)
  have hAy0 : Ainv y ≠ 0 := fun h0 ↦ hy0 (hinj (by rw [h0, Ainv.map_zero]))
  let x₀ : (birmanSchwingerPencil A S γ).domain :=
    ⟨‖Ainv y‖⁻¹ • Ainv y, A.domain.smul_mem _ (hAinv_mem y)⟩
  have hx₀1 : ‖(x₀ : H)‖ = 1 := by
    change ‖‖Ainv y‖⁻¹ • Ainv y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAy0)]
  have h0_le : ε - γ⁻¹ * ‖S.comp S‖ ≤ pencilMinimax A S 0 γ := by
    rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
    refine le_csInf ⟨_, x₀, Submodule.mem_top, hx₀1, rfl⟩ ?_
    rintro _ ⟨x, -, hx1, rfl⟩
    exact gap_sub_le_pencilRayleigh_of_norm_eq_one hA_gap S hγ hx1
  exact h0_le.trans (pencilMinimax_mono_index hAinv_mem hAinv_right S γ (Nat.zero_le n))

/-- **Gap lower bound for `pencilMinimax A S n γ`** whenever `H` has dimension exceeding `n`
(`FiniteDimensional ℝ H → n < Module.finrank ℝ H`): `ε - γ⁻¹ * ‖S.comp S‖ ≤ μ_n(γ)` for `0 < γ`. -/
theorem le_pencilMinimax_of_lt_finrank {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) {n : ℕ} (hn : FiniteDimensional ℝ H → n < Module.finrank ℝ H)
    {γ : ℝ} (hγ : 0 < γ) :
    ε - γ⁻¹ * ‖S.comp S‖ ≤ pencilMinimax A S n γ := by
  by_cases hfd : FiniteDimensional ℝ H
  · have hn_lt := hn hfd
    have hinj : Function.Injective Ainv := fun u v huv ↦ by
      have h1 := hAinv_right u; have h2 := hAinv_right v
      have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
      rw [heq] at h1; exact h1.symm.trans h2
    have hdom_top : ∀ y ∈ (⊤ : Submodule ℝ H), y ∈ A.domain := fun x _ ↦ by
      obtain ⟨y, rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) x
      exact hAinv_mem y
    have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ H) = Module.finrank ℝ H :=
      LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℝ) (M := H))
    obtain ⟨x₀, -, _, hx₀1⟩ := exists_mem_domain_orthogonal_unit_of_lt
      (A := A) (W := ⊤) (V := ⊥) (by rw [finrank_bot, htop_dim]; exact Nat.zero_lt_of_lt hn_lt)
      hdom_top
    have h0_le : ε - γ⁻¹ * ‖S.comp S‖ ≤ pencilMinimax A S 0 γ := by
      rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
      refine le_csInf ⟨_, x₀, Submodule.mem_top, hx₀1, rfl⟩ ?_
      rintro _ ⟨x, -, hx1, rfl⟩
      exact gap_sub_le_pencilRayleigh_of_norm_eq_one hA_gap S hγ hx1
    exact h0_le.trans (pencilMinimax_mono_index hAinv_mem hAinv_right S γ (Nat.zero_le n))
  · exact le_pencilMinimax_of_gap hfd hA_gap hAinv_mem hAinv_right S n hγ

/-- **Gap lower bound for the ground state `pencilMinimax A S 0 γ`** on any `[Nontrivial H]`
(including finite-dimensional `H`): `ε - γ⁻¹ * ‖S.comp S‖ ≤ μ_0(γ)` for `0 < γ`. -/
theorem le_pencilMinimax_zero_of_gap [Nontrivial H] {A : H →ₗ.[ℝ] H} {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (S : H →L[ℝ] H) {γ : ℝ} (hγ : 0 < γ) :
    ε - γ⁻¹ * ‖S.comp S‖ ≤ pencilMinimax A S 0 γ := by
  have hinj : Function.Injective Ainv := fun u v huv ↦ by
    have h1 := hAinv_right u; have h2 := hAinv_right v
    have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
    rw [heq] at h1; exact h1.symm.trans h2
  obtain ⟨y, hy0⟩ := exists_ne (0 : H)
  have hAy0 : Ainv y ≠ 0 := fun h0 ↦ hy0 (hinj (by rw [h0, Ainv.map_zero]))
  let x₀ : (birmanSchwingerPencil A S γ).domain :=
    ⟨‖Ainv y‖⁻¹ • Ainv y, A.domain.smul_mem _ (hAinv_mem y)⟩
  have hx₀1 : ‖(x₀ : H)‖ = 1 := by
    change ‖‖Ainv y‖⁻¹ • Ainv y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAy0)]
  rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
  refine le_csInf ⟨_, x₀, Submodule.mem_top, hx₀1, rfl⟩ ?_
  rintro _ ⟨x, -, hx1, rfl⟩
  exact gap_sub_le_pencilRayleigh_of_norm_eq_one hA_gap S hγ hx1

/-- **Small-coupling divergence**: if `S ≠ 0` and `A` is self-adjoint, then
`Tendsto (pencilMinimax A S 0) (𝓝[>] 0) atBot`. -/
theorem tendsto_pencilMinimax_zero_atBot [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {ε : ℝ}
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (hS_ne : S ≠ 0) :
    Tendsto (pencilMinimax A S 0) (𝓝[>] 0) atBot := by
  have hS_sym : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v
  have hex_dom : ∃ x : A.domain, S (x : H) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hker : (A.domain : Set H) ⊆ (S.ker : Set H) := fun x hx ↦
      LinearMap.mem_ker.mpr (hall ⟨x, hx⟩)
    have hcl : _root_.closure (A.domain : Set H) ⊆ (S.ker : Set H) :=
      S.isClosed_ker.closure_subset_iff.mpr hker
    rw [hA.dense_domain.closure_eq] at hcl
    exact hS_ne (ContinuousLinearMap.ext fun y ↦ LinearMap.mem_ker.mp (hcl (Set.mem_univ y)))
  obtain ⟨x₀, hSx₀⟩ := hex_dom
  have hx₀_ne : (x₀ : H) ≠ 0 := fun h ↦ hSx₀ (by rw [h, S.map_zero])
  let u : A.domain := ⟨‖(x₀ : H)‖⁻¹ • (x₀ : H), A.domain.smul_mem _ x₀.2⟩
  have hu1 : ‖(u : H)‖ = 1 := by
    change ‖‖(x₀ : H)‖⁻¹ • (x₀ : H)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne)]
  have hSu_ne : S (u : H) ≠ 0 := by
    change S (‖(x₀ : H)‖⁻¹ • (x₀ : H)) ≠ 0
    rw [ContinuousLinearMap.map_smul]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx₀_ne)) hSx₀
  have hSu_sq : 0 < ‖S (u : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hSu_ne)
  have hupper : ∀ γ : ℝ, pencilMinimax A S 0 γ ≤ ⟪(u : H), A u⟫_ℝ - γ⁻¹ * ‖S (u : H)‖ ^ 2 := by
    intro γ
    rw [pencilMinimax_zero, pencilSubspaceRayleighInf_def]
    let uγ : (birmanSchwingerPencil A S γ).domain := ⟨u.1, u.2⟩
    refine (csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S γ ⊤)
      ⟨uγ, Submodule.mem_top, hu1, rfl⟩).trans_eq ?_
    rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right,
      ← hS_sym (u : H) (S (u : H)), real_inner_self_eq_norm_sq]
    rfl
  rw [tendsto_atBot]
  intro b
  let B : ℝ := max 1 ((⟪(u : H), A u⟫_ℝ - b + 1) / ‖S (u : H)‖ ^ 2)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev : Set.Ioo 0 B⁻¹ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (inv_pos.mpr hB_pos)
  filter_upwards [hev] with γ ⟨hγ_pos, hγ_lt⟩
  have hB_le : B ≤ γ⁻¹ := (le_inv_comm₀ hB_pos hγ_pos).mpr hγ_lt.le
  have h1 : (⟪(u : H), A u⟫_ℝ - b + 1) / ‖S (u : H)‖ ^ 2 ≤ B := le_max_right _ _
  have h2 : ⟪(u : H), A u⟫_ℝ - b + 1 ≤ γ⁻¹ * ‖S (u : H)‖ ^ 2 :=
    (div_le_iff₀ hSu_sq).mp (h1.trans hB_le)
  linarith [hupper γ]

end VariationalMinimax

end LinearPMap
