module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility

/-!
# $p$-Adic Realizations of Filtered $(\varphi, N)$-Modules

This module constructs concrete rank-$1$ and rank-$2$ filtered $(\varphi, N)$-modules over
$\mathbb{Q}_p$: the Steinberg extension with nonzero monodromy, the weakly admissible
coordinate-swap involution, and the non-weakly-admissible scalar $p$-multiplication module.

## Main declarations

* `FilteredPhiNModule.padicRankOneModule`, `FilteredPhiNModule.padicInl`,
  `FilteredPhiNModule.padicSnd`: rank-$1$ filtered $(\varphi, N)$-modules over $\mathbb{Q}_p$ and
  coordinate maps on $\mathbb{Q}_p^2$.
* `FilteredPhiNModule.steinbergPadicModule`,
  `FilteredPhiNModule.steinbergPadicModule_monodromy_ne_zero`,
  `FilteredPhiNModule.steinbergPadicModule_strict_exact`: Steinberg filtered $(\varphi, N)$-module
  with nonzero monodromy fitting into a strict short exact sequence.
* `FilteredPhiNModule.swapPadicModule`, `FilteredPhiNModule.swapPadicModule_frobenius_ne_refl`,
  `FilteredPhiNModule.isWeaklyAdmissible_swapPadicModule`: coordinate-swap involution module
  witnessing nontrivial Frobenius and weak admissibility.
* `FilteredPhiNModule.scalarPPadicModule`,
  `FilteredPhiNModule.newtonEndpoint_scalarPPadicModule`,
  `FilteredPhiNModule.hodgeEndpoint_scalarPPadicModule`,
  `FilteredPhiNModule.not_isWeaklyAdmissible_scalarPPadicModule`: scalar $p$-multiplication module
  witnessing failure of weak admissibility.
-/

@[expose] public section

open scoped TensorProduct

namespace FilteredPhiNModule

section PadicRealizations
variable (p : ℕ) [hp : Fact p.Prime]

private lemma injective_baseChange_padic {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℚ_[p] E₁] [AddCommGroup E₂] [Module ℚ_[p] E₂]
    {f : E₁ →ₗ[ℚ_[p]] E₂} (hf : Function.Injective f) :
    Function.Injective (f.baseChange ℚ_[p]) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hcomp : (r.baseChange ℚ_[p]).comp (f.baseChange ℚ_[p]) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z

/-- Rank-$1$ filtered $(\varphi, N)$-module $(\mathbb{Q}_p, c \cdot \mathrm{id}, 0,
\mathrm{Fil}_{\mathrm{step}, 0})$ over $(p, \mathbb{Q}_p, \mathrm{id}, \mathbb{Q}_p)$ for a nonzero
scalar $c \in \mathbb{Q}_p^\times$. -/
noncomputable def padicRankOneModule (c : ℚ_[p]ˣ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] ℚ_[p] where
  frobenius :=
    { toFun := fun x ↦ (c : ℚ_[p]) * x
      invFun := fun x ↦ (↑c⁻¹ : ℚ_[p]) * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc]; simp
      right_inv := fun x ↦ by dsimp only; rw [← mul_assoc]; simp
      map_add' := fun x y ↦ mul_add (c : ℚ_[p]) x y
      map_smul' := fun a x ↦ by simp [mul_left_comm] }
  monodromy := 0
  filtration := Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) 0
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius _ := by
    change (0 : ℚ_[p]) = (p : ℚ_[p]) • ((c : ℚ_[p]) * 0)
    simp
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration 0

/-- The monodromy operator on `padicRankOneModule p c` is zero. -/
@[simp]
theorem padicRankOneModule_monodromy (c : ℚ_[p]ˣ) :
    (padicRankOneModule p c).monodromy = 0 := rfl

/-- The Hodge filtration on `padicRankOneModule p c` is the degree-$0$ step filtration. -/
@[simp]
theorem padicRankOneModule_filtration (c : ℚ_[p]ˣ) :
    (padicRankOneModule p c).filtration =
      Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) 0 := rfl

/-- **(a) Steinberg $p$-adic filtered $(\varphi, N)$-module** on $\mathbb{Q}_p^2 = \mathrm{Fin}\,2
\to \mathbb{Q}_p$, with $\varphi(x, y) = (x, p y)$, $N(x, y) = (y, 0)$, and step-$0$ Hodge
filtration. -/
noncomputable def steinbergPadicModule :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius :=
    { toFun := fun v ↦ ![v 0, (p : ℚ_[p]) * v 1]
      invFun := fun v ↦ ![v 0, (p : ℚ_[p])⁻¹ * v 1]
      left_inv := fun v ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        ext i; fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ hp0]
      right_inv := fun v ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hp0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  monodromy :=
    { toFun := fun v ↦ ![v 1, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp }
  filtration := Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0
  monodromy_nilpotent := ⟨2, by ext v i; fin_cases i <;> simp [sq]⟩
  monodromy_frobenius v := by
    ext i
    fin_cases i
    · change (p : ℚ_[p]) * v 1 = (p : ℚ_[p]) * v 1; rfl
    · change (0 : ℚ_[p]) = (p : ℚ_[p]) * ((p : ℚ_[p]) * 0); simp
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration 0

/-- The Hodge filtration on `steinbergPadicModule p` is the degree-$0$ step filtration. -/
@[simp]
theorem steinbergPadicModule_filtration :
    (steinbergPadicModule p).filtration =
      Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0 := rfl

/-- The Steinberg $p$-adic filtered $(\varphi, N)$-module has nonzero monodromy $N \ne 0$. -/
theorem steinbergPadicModule_monodromy_ne_zero :
    (steinbergPadicModule p).monodromy ≠ 0 := by
  intro h0
  have h1 : (steinbergPadicModule p).monodromy ![0, 1] 0 = 0 := by rw [h0]; rfl
  change (1 : ℚ_[p]) = 0 at h1
  exact one_ne_zero h1

/-- First-coordinate inclusion $\iota(x) = (x, 0)$ into $\mathbb{Q}_p^2$. -/
noncomputable def padicInl : ℚ_[p] →ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) where
  toFun x := ![x, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

/-- Evaluation of the first-coordinate inclusion `padicInl`. -/
@[simp, grind =]
theorem padicInl_apply (x : ℚ_[p]) : padicInl p x = ![x, 0] := rfl

/-- Second-coordinate projection $\pi(x, y) = y$ from $\mathbb{Q}_p^2$. -/
noncomputable def padicSnd : (Fin 2 → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.proj 1

/-- Evaluation of the second-coordinate projection `padicSnd`. -/
@[simp, grind =]
theorem padicSnd_apply (v : Fin 2 → ℚ_[p]) : padicSnd p v = v 1 := rfl

/-- The Steinberg module fits into a strict short exact sequence
$0 \to (\mathbb{Q}_p, \mathrm{id}, 0) \xrightarrow{\iota} \underline{D}_{\mathrm{St}}
\xrightarrow{\pi} (\mathbb{Q}_p, p \cdot \mathrm{id}, 0) \to 0$ of filtered $(\varphi, N)$-modules.
-/
theorem steinbergPadicModule_strict_exact :
    let M₁ := padicRankOneModule p 1
    let M₂ := padicRankOneModule p (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    let M := steinbergPadicModule p
    Function.Injective (padicInl p) ∧
      Function.Surjective (padicSnd p) ∧
      Function.Exact (padicInl p) (padicSnd p) ∧
      (∀ x, M.frobenius (padicInl p x) = padicInl p (M₁.frobenius x)) ∧
      (∀ v, padicSnd p (M.frobenius v) = M₂.frobenius (padicSnd p v)) ∧
      (∀ x, M.monodromy (padicInl p x) = padicInl p (M₁.monodromy x)) ∧
      (∀ v, padicSnd p (M.monodromy v) = M₂.monodromy (padicSnd p v)) ∧
      (∀ i, (M.filtration i).comap ((padicInl p).baseChange ℚ_[p]) = M₁.filtration i) ∧
      (∀ i, (M.filtration i).map ((padicSnd p).baseChange ℚ_[p]) = M₂.filtration i) := by
  refine ⟨fun x y hxy ↦ by simpa [padicInl_apply] using congrFun hxy 0,
    fun y ↦ ⟨![0, y], by simp⟩,
    fun v ↦ ?_,
    fun x ↦ by
      ext i; fin_cases i
      · change x = (1 : ℚ_[p]) * x; simp
      · change (p : ℚ_[p]) * 0 = 0; simp,
    fun v ↦ rfl,
    fun x ↦ by
      ext i; fin_cases i
      · rfl
      · rfl,
    fun v ↦ rfl,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [padicSnd_apply, Set.mem_range]
    refine ⟨fun hv1 ↦ ⟨v 0, by ext j; fin_cases j <;> simp [hv1]⟩, ?_⟩
    rintro ⟨x, rfl⟩; simp
  · simp only [steinbergPadicModule_filtration, padicRankOneModule_filtration,
      Submodule.stepZFiltration_apply]
    split_ifs with hi
    · exact Submodule.comap_top _
    · rw [Submodule.comap_bot, LinearMap.ker_eq_bot]
      exact injective_baseChange_padic p fun x y hxy ↦ by
        simpa [padicInl_apply] using congrFun hxy 0
  · simp only [steinbergPadicModule_filtration, padicRankOneModule_filtration,
      Submodule.stepZFiltration_apply]
    split_ifs with hi
    · rw [Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.lTensor_surjective ℚ_[p] fun y ↦ ⟨![0, y], by simp⟩
    · exact Submodule.map_bot _

/-- **(b) Coordinate-swap involution module** on $\mathbb{Q}_p^2$, with $\varphi(x, y) = (y, x)$,
$N = 0$, and step-$0$ Hodge filtration. -/
noncomputable def swapPadicModule :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius :=
    { toFun := fun v ↦ ![v 1, v 0]
      invFun := fun v ↦ ![v 1, v 0]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp }
  monodromy := 0
  filtration := Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius _ := by
    ext i; fin_cases i <;> (change (0 : ℚ_[p]) = (p : ℚ_[p]) * 0; simp)
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration 0

/-- The monodromy operator on `swapPadicModule p` is zero. -/
@[simp]
theorem swapPadicModule_monodromy :
    (swapPadicModule p).monodromy = 0 := rfl

/-- The Hodge filtration on `swapPadicModule p` is the degree-$0$ step filtration. -/
@[simp]
theorem swapPadicModule_filtration :
    (swapPadicModule p).filtration =
      Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0 := rfl

/-- On `swapPadicModule p`, the Frobenius automorphism $\varphi(x, y) = (y, x)$ is nontrivial
($\varphi \ne \mathrm{id}$). -/
theorem swapPadicModule_frobenius_ne_refl :
    (swapPadicModule p).frobenius ≠ LinearEquiv.refl ℚ_[p] (Fin 2 → ℚ_[p]) := by
  intro h
  have h0 : (swapPadicModule p).frobenius ![1, 0] 0 =
      LinearEquiv.refl ℚ_[p] (Fin 2 → ℚ_[p]) ![1, 0] 0 := by rw [h]; rfl
  change (0 : ℚ_[p]) = 1 at h0
  exact zero_ne_one h0

private lemma newtonEndpoint_eq_zero_of_sq_id {E : Type*} [AddCommGroup E] [Module ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] (φ : E ≃ₛₗ[(RingEquiv.refl ℚ_[p]).toRingHom] E)
    (hsq : ∀ x : E, φ (φ x) = x) :
    φ.newtonEndpoint (Padic.addValuation (p := p)) = 0 := by
  let b := Module.finBasis ℚ_[p] E
  let φlin : E →ₗ[ℚ_[p]] E :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun a x ↦ φ.map_smul a x }
  have hmat : b.semilinearToMatrix φ.toLinearMap = LinearMap.toMatrix b b φlin := by
    ext i j
    rw [Module.Basis.semilinearToMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have hcomp : φlin.comp φlin = LinearMap.id := by ext x; exact hsq x
  have hdet_sq : (LinearMap.toMatrix b b φlin).det * (LinearMap.toMatrix b b φlin).det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix_comp b b b φlin φlin, hcomp, LinearMap.toMatrix_id,
      Matrix.det_one]
  have hdet_ne : (LinearMap.toMatrix b b φlin).det ≠ 0 := fun hz ↦ by
    rw [hz, zero_mul] at hdet_sq; exact zero_ne_one hdet_sq
  have h2 : 2 * (Padic.addValuation (p := p)).intVal (LinearMap.toMatrix b b φlin).det = 0 := by
    have hm := (Padic.addValuation (p := p)).intVal_mul_of_ne_zero hdet_ne hdet_ne
    rw [hdet_sq, AddValuation.intVal_one] at hm
    omega
  rw [LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def, hmat]
  omega

/-- The coordinate-swap involution module `swapPadicModule p` is weakly admissible relative to
`Padic.addValuation`. -/
theorem isWeaklyAdmissible_swapPadicModule :
    (swapPadicModule p).IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  have hswap_sq : ∀ v : Fin 2 → ℚ_[p],
      (swapPadicModule p).frobenius ((swapPadicModule p).frobenius v) = v := fun v ↦ by
    ext i; fin_cases i <;> rfl
  have hN0 : (swapPadicModule p).newtonEndpoint (Padic.addValuation (p := p)) = 0 :=
    newtonEndpoint_eq_zero_of_sq_id p (swapPadicModule p).frobenius hswap_sq
  have hH0 : (swapPadicModule p).hodgeEndpoint = 0 := by
    rw [hodgeEndpoint_def, swapPadicModule_filtration, Submodule.hodgeEndpoint_stepZFiltration,
      zero_mul]
  refine ⟨by rw [hN0, hH0], fun D' hD' ↦ ?_⟩
  have hsubN0 : ((swapPadicModule p).subobject D' hD').newtonEndpoint
      (Padic.addValuation (p := p)) = 0 :=
    newtonEndpoint_eq_zero_of_sq_id p ((swapPadicModule p).subobject D' hD').frobenius fun x ↦ by
      apply Subtype.ext
      rw [subobject_frobenius, coe_restrictFrobenius, coe_restrictFrobenius]
      exact hswap_sq x.1
  have hsub_fil : ((swapPadicModule p).subobject D' hD').filtration =
      Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] D') 0 := by
    funext i
    simp only [subobject_filtration, swapPadicModule_filtration,
      Submodule.pullbackZFiltration_apply, Submodule.stepZFiltration_apply]
    split_ifs with hi
    · exact Submodule.comap_top _
    · rw [Submodule.comap_bot, LinearMap.ker_eq_bot]
      exact injective_baseChange_padic p D'.injective_subtype
  have hsubH0 : ((swapPadicModule p).subobject D' hD').hodgeEndpoint = 0 := by
    rw [hodgeEndpoint_def, hsub_fil, Submodule.hodgeEndpoint_stepZFiltration, zero_mul]
  rw [hsubN0, hsubH0]

/-- **(c) Scalar $p$-multiplication module** on $\mathbb{Q}_p^2$, with $\varphi(x, y) = (p x, p y)$,
$N = 0$, and step-$0$ Hodge filtration. -/
noncomputable def scalarPPadicModule :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius :=
    { toFun := fun v ↦ ![(p : ℚ_[p]) * v 0, (p : ℚ_[p]) * v 1]
      invFun := fun v ↦ ![(p : ℚ_[p])⁻¹ * v 0, (p : ℚ_[p])⁻¹ * v 1]
      left_inv := fun v ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        ext i; fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ hp0]
      right_inv := fun v ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hp0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  monodromy := 0
  filtration := Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0
  monodromy_nilpotent := ⟨1, by simp⟩
  monodromy_frobenius _ := by
    ext i; fin_cases i <;> (change (0 : ℚ_[p]) = (p : ℚ_[p]) * ((p : ℚ_[p]) * 0); simp)
  filtration_exhaustiveSeparatedDecreasing :=
    Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration 0

/-- The monodromy operator on `scalarPPadicModule p` is zero. -/
@[simp]
theorem scalarPPadicModule_monodromy :
    (scalarPPadicModule p).monodromy = 0 := rfl

/-- The Hodge filtration on `scalarPPadicModule p` is the degree-$0$ step filtration. -/
@[simp]
theorem scalarPPadicModule_filtration :
    (scalarPPadicModule p).filtration =
      Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) 0 := rfl

/-- The Newton endpoint of `scalarPPadicModule p` under `Padic.addValuation` equals $2$. -/
theorem newtonEndpoint_scalarPPadicModule :
    (scalarPPadicModule p).newtonEndpoint (Padic.addValuation (p := p)) = 2 := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  have hinv : (Padic.addValuation (p := p)).IsSigmaInvariant
      (RingEquiv.refl ℚ_[p]).toRingHom := fun _ ↦ rfl
  rw [newtonEndpoint_def, (scalarPPadicModule p).frobenius.newtonEndpoint_eq_basis hinv b,
    Module.Basis.newtonEndpoint_def]
  have hmat : b.semilinearToMatrix (scalarPPadicModule p).frobenius.toLinearMap =
      Matrix.diagonal (fun _ : Fin 2 ↦ (p : ℚ_[p])) := by
    ext i j
    rw [Module.Basis.semilinearToMatrix_apply, Pi.basisFun_repr, LinearEquiv.coe_coe,
      Pi.basisFun_apply]
    have hfrob : ∀ v : Fin 2 → ℚ_[p],
        (scalarPPadicModule p).frobenius v = ![(p : ℚ_[p]) * v 0, (p : ℚ_[p]) * v 1] :=
      fun _ ↦ rfl
    rw [hfrob]
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two,
    (Padic.addValuation (p := p)).intVal_mul_of_ne_zero
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast]
  norm_num

/-- The Hodge endpoint of `scalarPPadicModule p` equals $0$. -/
theorem hodgeEndpoint_scalarPPadicModule :
    (scalarPPadicModule p).hodgeEndpoint = 0 := by
  rw [hodgeEndpoint_def, scalarPPadicModule_filtration, Submodule.hodgeEndpoint_stepZFiltration,
    zero_mul]

/-- Because $t_{N, v_p} = 2 \ne 0 = t_H$, `scalarPPadicModule p` is not weakly admissible relative
to `Padic.addValuation`. -/
theorem not_isWeaklyAdmissible_scalarPPadicModule :
    ¬ (scalarPPadicModule p).IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  intro h
  have hEq := h.1
  rw [newtonEndpoint_scalarPPadicModule p, hodgeEndpoint_scalarPPadicModule p] at hEq
  omega

end PadicRealizations

end FilteredPhiNModule
