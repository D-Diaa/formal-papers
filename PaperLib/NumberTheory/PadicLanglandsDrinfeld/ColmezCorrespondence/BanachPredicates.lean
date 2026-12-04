/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicLanglandsDrinfeld.ColmezCorrespondence.BorelInduction

/-!
# Admissible Unitary Non-Ordinary Banach Representation Predicates on $\mathrm{GL}_2(\mathbb{Q}_p)$

Banach-representation predicates, determinant twists, central characters, non-ordinarity, and
continuous Banach equivalence invariance underlying Colmez's $p$-adic local Langlands
correspondence for $\mathrm{GL}_2(\mathbb{Q}_p)$.

## Main declarations

* **Irreducibility, Schur endomorphisms, and central characters**: `IsTopIrreducibleBanach`,
  `HasScalarContinuousEnd`, `HasGL2CentralChar`, `twistDetBanach`, `HasGL2CentralChar.unique`,
  `HasGL2CentralChar.twistDetBanach`, `exists_hasGL2CentralChar_of_hasScalarContinuousEnd`.
* **Admissible unitary non-ordinary Banach representations**:
  `IsAdmissibleUnitaryAbsIrredBanach`, `IsOrdinaryBanach`, `IsNonOrdinaryBanach`,
  `IsNonOrdinaryAdmissibleBanach`.
* **Continuous Banach equivalence and invariance**: `IsContBanachEquiv`,
  `IsContBanachEquiv.refl`, `IsContBanachEquiv.symm`, `IsContBanachEquiv.trans`,
  `IsContBanachEquiv.isAdmissibleBanach_iff`, `IsContBanachEquiv.isTopIrreducibleBanach_iff`,
  `IsContBanachEquiv.hasScalarContinuousEnd_iff`, `IsContBanachEquiv.not_finiteDimensional_iff`,
  `IsContBanachEquiv.hasGL2CentralChar_iff`, `IsContBanachEquiv.isOrdinaryBanach_iff`,
  `IsContBanachEquiv.isNonOrdinaryBanach_iff`,
  `isAdmissibleUnitaryAbsIrredBanach_iff_of_linearIsometryEquiv`,
  `isNonOrdinaryAdmissibleBanach_iff_of_linearIsometryEquiv`.
-/

public section

open scoped Topology MatrixGroups Matrix

namespace PadicLanglands

private lemma scalar_units_comm {R : Type*} [CommRing R] (u : Rˣ) (g : GL (Fin 2) R) :
    Units.map (Matrix.scalar (Fin 2)).toMonoidHom u * g =
      g * Units.map (Matrix.scalar (Fin 2)).toMonoidHom u := by
  ext i j; exact congrFun (congrFun (Matrix.scalar_commute (u : R) (fun _ ↦ Commute.all _ _)
    (g : Matrix (Fin 2) (Fin 2) R)) i) j

private lemma det_scalar_units {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (Units.map (Matrix.scalar (Fin 2)).toMonoidHom u) = u ^ 2 := by
  ext; change (Matrix.scalar (Fin 2) (u : R)).det = (u : R) ^ 2
  rw [Matrix.scalar_apply, Matrix.det_diagonal]; simp [sq]

/-! ### 1. Basic Banach Predicates and Central Characters -/

section BanachBasic
variable {L G B : Type*} [NormedField L] [Group G] [NormedAddCommGroup B] [NormedSpace L B]

/-- Topological irreducibility: `B` is nontrivial and its only closed `G`-invariant `L`-submodules
are `⊥` and `⊤`. -/
@[expose] def IsTopIrreducibleBanach (π : ContRepresentation L G B) : Prop :=
  Nontrivial B ∧ ∀ W : Submodule L B, IsClosed (W : Set B) →
    (∀ (g : G) (v : B), v ∈ W → π g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unfolding characterization of `IsTopIrreducibleBanach`. -/
@[simp, grind =] theorem isTopIrreducibleBanach_iff {π : ContRepresentation L G B} :
    IsTopIrreducibleBanach π ↔ Nontrivial B ∧ ∀ W : Submodule L B, IsClosed (W : Set B) →
      (∀ (g : G) (v : B), v ∈ W → π g v ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- Every continuous `G`-equivariant `L`-linear endomorphism of `B` is scalar. -/
@[expose] def HasScalarContinuousEnd (π : ContRepresentation L G B) : Prop :=
  ∀ f : B →L[L] B, (∀ (g : G) (v : B), f (π g v) = π g (f v)) →
    ∃ c : L, f = c • ContinuousLinearMap.id L B

/-- Unfolding characterization of `HasScalarContinuousEnd`. -/
@[simp, grind =] theorem hasScalarContinuousEnd_iff {π : ContRepresentation L G B} :
    HasScalarContinuousEnd π ↔ ∀ f : B →L[L] B, (∀ (g : G) (v : B), f (π g v) = π g (f v)) →
      ∃ c : L, f = c • ContinuousLinearMap.id L B := Iff.rfl
end BanachBasic

section GL2CentralChar
variable (p : ℕ) [Fact p.Prime] {L B : Type*} [NormedField L] [NormedAddCommGroup B]
  [NormedSpace L B]

/-- Central character `ω : ℚ_[p]ˣ →* Lˣ` of a continuous `GL (Fin 2) ℚ_[p]`-representation. -/
@[expose] def HasGL2CentralChar (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B)
    (ω : ℚ_[p]ˣ →* Lˣ) : Prop :=
  ∀ (z : ℚ_[p]ˣ) (v : B), π (Units.map (Matrix.scalar (Fin 2)).toMonoidHom z) v = (ω z : L) • v

/-- Unfolding characterization of `HasGL2CentralChar`. -/
@[simp, grind =] theorem hasGL2CentralChar_iff {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B}
    {ω : ℚ_[p]ˣ →* Lˣ} : HasGL2CentralChar p π ω ↔ ∀ (z : ℚ_[p]ˣ) (v : B),
      π (Units.map (Matrix.scalar (Fin 2)).toMonoidHom z) v = (ω z : L) • v := Iff.rfl

/-- Determinant-character twist `π ⊗ (η ∘ det)` of a continuous `GL (Fin 2) ℚ_[p]`-rep. -/
noncomputable def twistDetBanach (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B)
    (η : ℚ_[p]ˣ →ₜ* Lˣ) : ContRepresentation L (GL (Fin 2) ℚ_[p]) B :=
  .ofMonoidHom
    { toFun g := (η (Matrix.GeneralLinearGroup.det g) : L) • π g
      map_one' := by ext v; simp
      map_mul' g h := by
        ext v; change (η (Matrix.GeneralLinearGroup.det (g * h)) : L) • π (g * h) v =
          (η (Matrix.GeneralLinearGroup.det g) : L) •
            π g ((η (Matrix.GeneralLinearGroup.det h) : L) • π h v)
        rw [map_mul, map_mul, Units.val_mul, map_mul, map_smul, mul_smul]; rfl }

/-- Evaluation formula for the determinant-character twist `twistDetBanach p π η`. -/
@[simp, grind =] theorem twistDetBanach_apply (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B)
    (η : ℚ_[p]ˣ →ₜ* Lˣ) (g : GL (Fin 2) ℚ_[p]) (v : B) :
    twistDetBanach p π η g v = (η (Matrix.GeneralLinearGroup.det g) : L) • π g v := by
  rw [twistDetBanach]; rfl
end GL2CentralChar

section GL2CentralCharLemmas
variable {p : ℕ} [Fact p.Prime] {L B : Type*} [NormedField L] [NormedAddCommGroup B]
  [NormedSpace L B]

/-- On a nontrivial space, the central character of a `GL (Fin 2) ℚ_[p]`-rep is unique. -/
theorem HasGL2CentralChar.unique [Nontrivial B]
    {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B} {ω₁ ω₂ : ℚ_[p]ˣ →* Lˣ}
    (h₁ : HasGL2CentralChar p π ω₁) (h₂ : HasGL2CentralChar p π ω₂) : ω₁ = ω₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : B)
  ext z; exact smul_left_injective L hv ((h₁ z v).symm.trans (h₂ z v))

/-- Twisting `π` by `η ∘ det` multiplies its central character by `η ^ 2`. -/
theorem HasGL2CentralChar.twistDetBanach {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B}
    {ω : ℚ_[p]ˣ →* Lˣ} (hπ : HasGL2CentralChar p π ω) (η : ℚ_[p]ˣ →ₜ* Lˣ) :
    HasGL2CentralChar p (PadicLanglands.twistDetBanach p π η) (ω * η.toMonoidHom ^ 2) := fun z v ↦
  by rw [twistDetBanach_apply, hπ z v, det_scalar_units, map_pow, smul_smul, mul_comm]; rfl
end GL2CentralCharLemmas

/-- Every nontrivial continuous `GL (Fin 2) ℚ_[p]`-rep with scalar continuous endomorphisms
admits a unique central character `ω : ℚ_[p]ˣ →* Lˣ`. -/
theorem exists_hasGL2CentralChar_of_hasScalarContinuousEnd (p : ℕ) [Fact p.Prime] {L B : Type*}
    [NormedField L] [NormedAddCommGroup B] [NormedSpace L B] [Nontrivial B]
    {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B} (hschur : HasScalarContinuousEnd π) :
    ∃! ω : ℚ_[p]ˣ →* Lˣ, HasGL2CentralChar p π ω := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : B)
  let s (z : ℚ_[p]ˣ) := Units.map (Matrix.scalar (Fin 2)).toMonoidHom z
  choose c hc using fun z : ℚ_[p]ˣ ↦ hschur (π (s z)) fun g v ↦ by
    change (π (s z) * π g) v = (π g * π (s z)) v; rw [← map_mul, ← map_mul, scalar_units_comm]
  have h1 : c 1 = 1 :=
    smul_left_injective L hv₀ (by simpa [s] using (DFunLike.congr_fun (hc 1) v₀).symm)
  have hmul : ∀ z₁ z₂ : ℚ_[p]ˣ, c (z₁ * z₂) = c z₁ * c z₂ := fun z₁ z₂ ↦ by
    apply smul_left_injective L hv₀
    have hact : π (s (z₁ * z₂)) v₀ = c (z₁ * z₂) • v₀ := by
      simpa using DFunLike.congr_fun (hc (z₁ * z₂)) v₀
    rw [show π (s (z₁ * z₂)) v₀ = π (s z₁) (π (s z₂) v₀) from by
      simp only [s, map_mul]; rfl, hc z₁, hc z₂] at hact
    simpa [smul_smul, mul_comm] using hact.symm
  let ω : ℚ_[p]ˣ →* Lˣ :=
    { toFun z := ⟨c z, c z⁻¹, by rw [← hmul, mul_inv_cancel, h1],
        by rw [← hmul, inv_mul_cancel, h1]⟩
      map_one' := Units.ext h1, map_mul' z₁ z₂ := Units.ext (hmul z₁ z₂) }
  exact ⟨ω, fun z v ↦ by simpa [ω, s] using DFunLike.congr_fun (hc z) v,
    fun ω' hω' ↦ hω'.unique fun z v ↦ by simpa [ω, s] using DFunLike.congr_fun (hc z) v⟩

/-! ### 2. Admissible Unitary Non-Ordinary Banach Representations -/

section AdmissibleAbsIrred
variable (p : ℕ) [Fact p.Prime] {L B : Type} [NormedField L] [NormedAddCommGroup B]
  [NormedSpace L B]

/-- Infinite-dimensional admissible unitary absolutely irreducible Banach rep of `GL₂(ℚ_[p])`. -/
@[expose] def IsAdmissibleUnitaryAbsIrredBanach (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B) :
    Prop :=
  ¬ FiniteDimensional L B ∧ π.IsBanachNormUnitary ∧ π.IsAdmissibleBanach ∧
    IsTopIrreducibleBanach π ∧ HasScalarContinuousEnd π

/-- Unfolding characterization of `IsAdmissibleUnitaryAbsIrredBanach`. -/
@[simp, grind =] theorem isAdmissibleUnitaryAbsIrredBanach_iff
    {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B} :
    IsAdmissibleUnitaryAbsIrredBanach p π ↔ ¬ FiniteDimensional L B ∧ π.IsBanachNormUnitary ∧
      π.IsAdmissibleBanach ∧ IsTopIrreducibleBanach π ∧ HasScalarContinuousEnd π := Iff.rfl

/-- A continuous Banach representation `π` of `GL₂(ℚ_[p])` is **ordinary** if it is a continuous
`GL₂(ℚ_[p])`-equivariant quotient of a closed invariant subspace of some continuous unitary Borel
parabolic induction `contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂`. -/
@[expose] def IsOrdinaryBanach (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B) : Prop :=
  ∃ (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ) (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1) (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1)
    (W : Submodule L (ContBorelIndCarrier p L χ₁ χ₂)),
    IsClosed (W : Set (ContBorelIndCarrier p L χ₁ χ₂)) ∧
    ∃ (hWinv : ∀ (g : GL (Fin 2) ℚ_[p]) (v : ContBorelIndCarrier p L χ₁ χ₂),
      v ∈ W → contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g v ∈ W)
      (f : W →L[L] B), Function.Surjective f ∧
        ∀ (g : GL (Fin 2) ℚ_[p]) (w : W),
          f ⟨contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g w.1, hWinv g w.1 w.2⟩ = π g (f w)

/-- Unfolding characterization of `IsOrdinaryBanach`. -/
theorem isOrdinaryBanach_iff {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B} :
    IsOrdinaryBanach p π ↔ ∃ (χ₁ χ₂ : ℚ_[p]ˣ →ₜ* Lˣ) (hχ₁ : ∀ x, ‖(χ₁ x : L)‖ = 1)
      (hχ₂ : ∀ x, ‖(χ₂ x : L)‖ = 1) (W : Submodule L (ContBorelIndCarrier p L χ₁ χ₂)),
      IsClosed (W : Set (ContBorelIndCarrier p L χ₁ χ₂)) ∧
      ∃ (hWinv : ∀ (g : GL (Fin 2) ℚ_[p]) (v : ContBorelIndCarrier p L χ₁ χ₂),
        v ∈ W → contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g v ∈ W) (f : W →L[L] B),
        Function.Surjective f ∧ ∀ (g : GL (Fin 2) ℚ_[p]) (w : W),
          f ⟨contBorelParabolicInd p L χ₁ χ₂ hχ₁ hχ₂ g w.1, hWinv g w.1 w.2⟩ = π g (f w) := Iff.rfl

/-- A continuous Banach representation `π` of `GL₂(ℚ_[p])` is **non-ordinary** if it is not a
continuous subquotient of any continuous unitary Borel parabolic induction. -/
@[expose] def IsNonOrdinaryBanach (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B) : Prop :=
  ¬ IsOrdinaryBanach p π

/-- Unfolding characterization of `IsNonOrdinaryBanach`. -/
theorem isNonOrdinaryBanach_iff {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B} :
    IsNonOrdinaryBanach p π ↔ ¬ IsOrdinaryBanach p π := Iff.rfl

/-- Non-ordinary infinite-dimensional admissible unitary absolutely irreducible Banach rep of
`GL₂(ℚ_[p])`: the exact Banach side of Colmez's correspondence for irreducible Galois reps. -/
@[expose] def IsNonOrdinaryAdmissibleBanach (π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B) :
    Prop := IsAdmissibleUnitaryAbsIrredBanach p π ∧ IsNonOrdinaryBanach p π

/-- Unfolding characterization of `IsNonOrdinaryAdmissibleBanach`. -/
theorem isNonOrdinaryAdmissibleBanach_iff
    {π : ContRepresentation L (GL (Fin 2) ℚ_[p]) B} :
    IsNonOrdinaryAdmissibleBanach p π ↔
      IsAdmissibleUnitaryAbsIrredBanach p π ∧ IsNonOrdinaryBanach p π := Iff.rfl
end AdmissibleAbsIrred

/-! ### 3. Continuous Banach Equivalence and Invariance -/

section ContBanachEquiv
variable {L G B₁ B₂ : Type*} [NormedField L] [Group G]
  [NormedAddCommGroup B₁] [NormedSpace L B₁] [NormedAddCommGroup B₂] [NormedSpace L B₂]

/-- Existence of a `G`-equivariant continuous `L`-linear isomorphism `B₁ ≃L[L] B₂`. -/
@[expose] def IsContBanachEquiv (π₁ : ContRepresentation L G B₁) (π₂ : ContRepresentation L G B₂) :
    Prop := ∃ e : B₁ ≃L[L] B₂, ∀ (g : G) (v : B₁), e (π₁ g v) = π₂ g (e v)

/-- Unfolding characterization of `IsContBanachEquiv`. -/
@[simp, grind =] theorem isContBanachEquiv_iff {π₁ : ContRepresentation L G B₁}
    {π₂ : ContRepresentation L G B₂} :
    IsContBanachEquiv π₁ π₂ ↔ ∃ e : B₁ ≃L[L] B₂, ∀ (g : G) (v : B₁), e (π₁ g v) = π₂ g (e v) :=
  Iff.rfl

/-- Reflexivity of `IsContBanachEquiv`. -/
theorem IsContBanachEquiv.refl (π : ContRepresentation L G B₁) : IsContBanachEquiv π π :=
  ⟨ContinuousLinearEquiv.refl L B₁, fun _ _ ↦ rfl⟩

/-- Symmetry of `IsContBanachEquiv`. -/
theorem IsContBanachEquiv.symm {π₁ : ContRepresentation L G B₁} {π₂ : ContRepresentation L G B₂}
    (h : IsContBanachEquiv π₁ π₂) : IsContBanachEquiv π₂ π₁ :=
  let ⟨e, he⟩ := h; ⟨e.symm, fun g w ↦ e.injective (by simpa using (he g (e.symm w)).symm)⟩

/-- Transitivity of `IsContBanachEquiv`. -/
theorem IsContBanachEquiv.trans {B₃ : Type*} [NormedAddCommGroup B₃] [NormedSpace L B₃]
    {π₁ : ContRepresentation L G B₁} {π₂ : ContRepresentation L G B₂}
    {π₃ : ContRepresentation L G B₃} (h₁₂ : IsContBanachEquiv π₁ π₂)
    (h₂₃ : IsContBanachEquiv π₂ π₃) : IsContBanachEquiv π₁ π₃ :=
  let ⟨e₁, he₁⟩ := h₁₂; let ⟨e₂, he₂⟩ := h₂₃; ⟨e₁.trans e₂, fun g v ↦ by simp [he₁, he₂]⟩

/-- Continuous Banach equivalence preserves and reflects `IsAdmissibleBanach`. -/
theorem IsContBanachEquiv.isAdmissibleBanach_iff [TopologicalSpace G] [IsTopologicalGroup G]
    {π₁ : ContRepresentation L G B₁} {π₂ : ContRepresentation L G B₂}
    (h : IsContBanachEquiv π₁ π₂) : π₁.IsAdmissibleBanach ↔ π₂.IsAdmissibleBanach :=
  let ⟨e, he⟩ := h; ContRepresentation.isAdmissibleBanach_iff_of_continuousLinearEquiv e he

private lemma isTopIrreducibleBanach_of_equiv {π₁ : ContRepresentation L G B₁}
    {π₂ : ContRepresentation L G B₂} (h : IsContBanachEquiv π₁ π₂)
    (h₁ : IsTopIrreducibleBanach π₁) : IsTopIrreducibleBanach π₂ := by
  obtain ⟨e, he⟩ := h; obtain ⟨hnt, hirr⟩ := h₁; have : Nontrivial B₁ := hnt
  refine ⟨e.symm.toEquiv.nontrivial, fun W hWclosed hWinv ↦ ?_⟩
  rcases hirr (W.comap e.toLinearMap) (hWclosed.preimage e.continuous)
      (fun g v hv ↦ by change e (π₁ g v) ∈ W; rw [he]; exact hWinv g (e v) hv) with hbot | htop
  · left; ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ (Submodule.mem_bot L).mp hw ▸ W.zero_mem⟩
    have hmem : e.symm w ∈ W.comap e.toLinearMap := by change e (e.symm w) ∈ W; simpa using hw
    rw [hbot, Submodule.mem_bot] at hmem; simpa using congrArg e hmem
  · right; ext w; exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ by
      simpa using (htop ▸ Submodule.mem_top : e.symm w ∈ W.comap e.toLinearMap)⟩

/-- Continuous Banach equivalence preserves and reflects `IsTopIrreducibleBanach`. -/
theorem IsContBanachEquiv.isTopIrreducibleBanach_iff {π₁ : ContRepresentation L G B₁}
    {π₂ : ContRepresentation L G B₂} (h : IsContBanachEquiv π₁ π₂) :
    IsTopIrreducibleBanach π₁ ↔ IsTopIrreducibleBanach π₂ :=
  ⟨isTopIrreducibleBanach_of_equiv h, isTopIrreducibleBanach_of_equiv h.symm⟩

private lemma hasScalarContinuousEnd_of_equiv {π₁ : ContRepresentation L G B₁}
    {π₂ : ContRepresentation L G B₂} (h : IsContBanachEquiv π₁ π₂)
    (hschur : HasScalarContinuousEnd π₁) : HasScalarContinuousEnd π₂ := by
  obtain ⟨e, he⟩ := h; intro f hf
  let f₁ : B₁ →L[L] B₁ := e.symm.toContinuousLinearMap.comp (f.comp e.toContinuousLinearMap)
  obtain ⟨c, hc⟩ := hschur f₁ fun g v ↦ e.injective <| by
    change e (e.symm (f (e (π₁ g v)))) = e (π₁ g (e.symm (f (e v))))
    rw [ContinuousLinearEquiv.apply_symm_apply, he, hf, he, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨c, ContinuousLinearMap.ext fun w ↦ by
    simpa [f₁] using congrArg e (DFunLike.congr_fun hc (e.symm w))⟩

/-- Continuous Banach equivalence preserves and reflects `HasScalarContinuousEnd`. -/
theorem IsContBanachEquiv.hasScalarContinuousEnd_iff {π₁ : ContRepresentation L G B₁}
    {π₂ : ContRepresentation L G B₂} (h : IsContBanachEquiv π₁ π₂) :
    HasScalarContinuousEnd π₁ ↔ HasScalarContinuousEnd π₂ :=
  ⟨hasScalarContinuousEnd_of_equiv h, hasScalarContinuousEnd_of_equiv h.symm⟩

/-- Continuous Banach equivalence preserves and reflects infinite-dimensionality. -/
theorem IsContBanachEquiv.not_finiteDimensional_iff {π₁ : ContRepresentation L G B₁}
    {π₂ : ContRepresentation L G B₂} (h : IsContBanachEquiv π₁ π₂) :
    ¬ FiniteDimensional L B₁ ↔ ¬ FiniteDimensional L B₂ :=
  let ⟨e, _⟩ := h; not_congr
    ⟨fun _ ↦ e.toLinearEquiv.finiteDimensional, fun _ ↦ e.symm.toLinearEquiv.finiteDimensional⟩
end ContBanachEquiv

section GL2EquivInvariance
variable {p : ℕ} [Fact p.Prime] {L B₁ B₂ : Type} [NormedField L]
  [NormedAddCommGroup B₁] [NormedSpace L B₁] [NormedAddCommGroup B₂] [NormedSpace L B₂]
  {π₁ : ContRepresentation L (GL (Fin 2) ℚ_[p]) B₁}
  {π₂ : ContRepresentation L (GL (Fin 2) ℚ_[p]) B₂}

/-- Continuous Banach equivalence preserves and reflects central characters. -/
theorem IsContBanachEquiv.hasGL2CentralChar_iff (h : IsContBanachEquiv π₁ π₂) (ω : ℚ_[p]ˣ →* Lˣ) :
    HasGL2CentralChar p π₁ ω ↔ HasGL2CentralChar p π₂ ω := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun h₁ z w ↦ ?_, fun h₂ z v ↦ e.injective (by rw [he, h₂, map_smul])⟩
  have hEq := (he (Units.map (Matrix.scalar (Fin 2)).toMonoidHom z) (e.symm w)).symm
  rwa [h₁, map_smul, ContinuousLinearEquiv.apply_symm_apply] at hEq

private lemma isOrdinaryBanach_of_equiv (h : IsContBanachEquiv π₁ π₂)
    (hord : IsOrdinaryBanach p π₁) : IsOrdinaryBanach p π₂ := by
  obtain ⟨e, he⟩ := h; obtain ⟨χ₁, χ₂, hχ₁, hχ₂, W, hWc, hWi, f, hfs, hfe⟩ := hord
  exact ⟨χ₁, χ₂, hχ₁, hχ₂, W, hWc, hWi, e.toContinuousLinearMap.comp f, e.surjective.comp hfs,
    fun g w ↦ by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hfe, he]⟩

/-- Continuous Banach equivalence preserves and reflects `IsOrdinaryBanach`. -/
theorem IsContBanachEquiv.isOrdinaryBanach_iff (h : IsContBanachEquiv π₁ π₂) :
    IsOrdinaryBanach p π₁ ↔ IsOrdinaryBanach p π₂ :=
  ⟨isOrdinaryBanach_of_equiv h, isOrdinaryBanach_of_equiv h.symm⟩

/-- Continuous Banach equivalence preserves and reflects `IsNonOrdinaryBanach`. -/
theorem IsContBanachEquiv.isNonOrdinaryBanach_iff (h : IsContBanachEquiv π₁ π₂) :
    IsNonOrdinaryBanach p π₁ ↔ IsNonOrdinaryBanach p π₂ := not_congr h.isOrdinaryBanach_iff

/-- An equivariant linear isometric equivalence preserves `IsAdmissibleUnitaryAbsIrredBanach`. -/
theorem isAdmissibleUnitaryAbsIrredBanach_iff_of_linearIsometryEquiv (e : B₁ ≃ₗᵢ[L] B₂)
    (he : ∀ (g : GL (Fin 2) ℚ_[p]) (v : B₁), e (π₁ g v) = π₂ g (e v)) :
    IsAdmissibleUnitaryAbsIrredBanach p π₁ ↔ IsAdmissibleUnitaryAbsIrredBanach p π₂ := by
  have heq : IsContBanachEquiv π₁ π₂ := ⟨e.toContinuousLinearEquiv, he⟩
  rw [isAdmissibleUnitaryAbsIrredBanach_iff, isAdmissibleUnitaryAbsIrredBanach_iff,
    heq.not_finiteDimensional_iff, ContRepresentation.isBanachNormUnitary_iff_of_linearIsometryEquiv
      e he, heq.isAdmissibleBanach_iff, heq.isTopIrreducibleBanach_iff,
    heq.hasScalarContinuousEnd_iff]

/-- An equivariant linear isometric equivalence preserves `IsNonOrdinaryAdmissibleBanach`. -/
theorem isNonOrdinaryAdmissibleBanach_iff_of_linearIsometryEquiv (e : B₁ ≃ₗᵢ[L] B₂)
    (he : ∀ (g : GL (Fin 2) ℚ_[p]) (v : B₁), e (π₁ g v) = π₂ g (e v)) :
    IsNonOrdinaryAdmissibleBanach p π₁ ↔ IsNonOrdinaryAdmissibleBanach p π₂ := by
  have heq : IsContBanachEquiv π₁ π₂ := ⟨e.toContinuousLinearEquiv, he⟩
  rw [isNonOrdinaryAdmissibleBanach_iff, isNonOrdinaryAdmissibleBanach_iff,
    isAdmissibleUnitaryAbsIrredBanach_iff_of_linearIsometryEquiv e he, heq.isNonOrdinaryBanach_iff]
end GL2EquivInvariance

end PadicLanglands
