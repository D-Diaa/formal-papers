module

public import PaperLib.Geometry.Lie.ParaKahler.Basic

/-!
# Canonical Phase Spaces, Doubled Spaces, Transport, and Witnesses for Para-Kähler Lie Algebras

Canonical phase spaces `Φ(V) = V × Module.Dual R V`, canonical doubled spaces `T(V) = V × V`,
equivalence transport, and `[Nontrivial]` separation witnesses for para-Kähler and
hyper-para-Kähler Lie algebras over a commutative ring `R`:

1. **Canonical phase space `Φ(V)` and identification**: `LinearMap.PhaseSpace`,
   `LinearMap.phaseMetric`, `LinearMap.phaseSymplectic` (reusing `LinearMap.BilinForm.cotangent`),
   `LinearMap.phaseParaComplex`, nondegeneracy characterizations, eigenspace identifications,
   and `IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat` / `IsParaKahlerLieAlgebra.phaseSpaceEquiv`.
2. **Canonical doubled space `T(V) = V × V`**: `LinearMap.doubleMetric`,
   `LinearMap.doubleSymplectic`, `LinearMap.doubleParaComplex`, `LinearMap.doubleComplex`,
   `LinearMap.doubleToPhaseSpace`, `LinearMap.doubleToPhaseSpaceEquiv`,
   `LinearMap.doubleToPhaseSpaceEquivOfNondegenerate`, and abelian para-Kähler / hyper-para-Kähler
   structures on `V × V`.
3. **Transport along `LinearEquiv`**: `IsParaKahlerLieAlgebra.ofLinearEquiv`,
   `isParaKahlerLieAlgebra_iff_of_linearEquiv`, `IsParaKahlerLieAlgebra.pullback`,
   `IsHyperParaKahlerLieAlgebra.ofLinearEquiv`, `isHyperParaKahlerLieAlgebra_iff_of_linearEquiv`,
   and `IsHyperParaKahlerLieAlgebra.pullback`.
4. **Nontrivial positive and negative witnesses**: `LinearMap.paraKahlerWitness` and
   `LinearMap.hyperParaKahlerWitness`.

## Main declarations

- `LinearMap.PhaseSpace`, `LinearMap.phaseMetric`, `LinearMap.phaseSymplectic`,
  `LinearMap.phaseParaComplex`, `LinearMap.BilinForm.nondegenerate_cotangent_iff`,
  `LinearMap.BilinForm.nondegenerate_cotangent`, `LinearMap.nondegenerate_phaseMetric_iff`,
  `LinearMap.nondegenerate_phaseMetric`, `LinearMap.paraKahlerOmega_phaseMetric_phaseParaComplex`,
  `LinearMap.posEigenSubmodule_phaseParaComplex`, `LinearMap.negEigenSubmodule_phaseParaComplex`,
  `LinearMap.isParaKahlerLieAlgebra_phaseSpace_zero`,
  `LinearMap.IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat`,
  `LinearMap.IsParaKahlerLieAlgebra.phaseSpaceEquiv`.
- `LinearMap.doubleMetric`, `LinearMap.doubleSymplectic`, `LinearMap.doubleParaComplex`,
  `LinearMap.doubleComplex`, `LinearMap.paraKahlerOmega_doubleMetric_doubleParaComplex`,
  `LinearMap.doubleToPhaseSpace`, `LinearMap.doubleToPhaseSpaceEquiv`,
  `LinearMap.doubleToPhaseSpaceEquivOfNondegenerate`,
  `LinearMap.isParaKahlerLieAlgebra_doubleSpace_zero`,
  `LinearMap.isHyperParaKahlerLieAlgebra_doubleSpace_zero`.
- `LinearMap.IsParaKahlerLieAlgebra.ofLinearEquiv`, `LinearMap.IsParaKahlerLieAlgebra.pullback`,
  `LinearMap.IsHyperParaKahlerLieAlgebra.ofLinearEquiv`,
  `LinearMap.IsHyperParaKahlerLieAlgebra.pullback`.
- `LinearMap.paraKahlerWitness`, `LinearMap.hyperParaKahlerWitness`.
-/

@[expose] public section

namespace LinearMap

private lemma two_nsmul_inj_of_inv {R M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] : Function.Injective (fun x : M ↦ (2 : ℕ) • x) :=
  fun a b hab ↦ by
    dsimp only at hab
    have hsub : (2 : ℕ) • (a - b) = 0 := by rw [smul_sub, hab, sub_self]
    rw [two_nsmul, add_eq_zero_iff_eq_neg] at hsub
    exact sub_eq_zero.mp (TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R) hsub)

/-! ### 1. Canonical Phase Space `Φ(V) = V × V*` and Phase-Space Identification -/

section PhaseSpaceSemiring
variable (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The canonical phase space `Φ(V) = V × Module.Dual R V` of an `R`-module `V`. -/
abbrev PhaseSpace : Type _ := V × Module.Dual R V

/-- The canonical neutral symmetric pairing `phaseMetric R V (u, α) (v, β) = α v + β u`. -/
def phaseMetric : LinearMap.BilinForm R (PhaseSpace R V) :=
  (LinearMap.id : Module.Dual R V →ₗ[R] Module.Dual R V).compl₁₂
      (LinearMap.snd R V (Module.Dual R V)) (LinearMap.fst R V (Module.Dual R V)) +
    (Module.Dual.eval R V).compl₁₂ (LinearMap.fst R V (Module.Dual R V))
      (LinearMap.snd R V (Module.Dual R V))

/-- Definitional unfolding of `LinearMap.phaseMetric`. -/
theorem phaseMetric_def :
    phaseMetric R V =
      (LinearMap.id : Module.Dual R V →ₗ[R] Module.Dual R V).compl₁₂
          (LinearMap.snd R V (Module.Dual R V)) (LinearMap.fst R V (Module.Dual R V)) +
        (Module.Dual.eval R V).compl₁₂ (LinearMap.fst R V (Module.Dual R V))
          (LinearMap.snd R V (Module.Dual R V)) := rfl

@[simp, grind =] theorem phaseMetric_apply (x y : PhaseSpace R V) :
    phaseMetric R V x y = x.2 y.1 + y.2 x.1 := rfl

variable {R V}

/-- `phaseMetric R V` is symmetric over any commutative semiring `R`. -/
theorem isSymm_phaseMetric : (phaseMetric R V).IsSymm := ⟨fun _ _ ↦ add_comm _ _⟩
end PhaseSpaceSemiring

section PhaseSpaceRing
variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The canonical symplectic form `Ω₀` on `PhaseSpace R V`, reusing
`PaperLib.LinearMap.BilinForm.cotangent R V`. -/
abbrev phaseSymplectic : LinearMap.BilinForm R (PhaseSpace R V) :=
  PaperLib.LinearMap.BilinForm.cotangent R V

/-- The canonical para-complex involution `K₀(u, α) = (u, -α)` on `PhaseSpace R V`. -/
def phaseParaComplex : Module.End R (PhaseSpace R V) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- Definitional unfolding of `LinearMap.phaseParaComplex`. -/
theorem phaseParaComplex_def :
    phaseParaComplex R V = LinearMap.prodMap LinearMap.id (-LinearMap.id) := rfl

@[simp, grind =] theorem phaseParaComplex_apply (x : PhaseSpace R V) :
    phaseParaComplex R V x = (x.1, -x.2) := rfl

variable {R V}

/-- `PaperLib.LinearMap.BilinForm.cotangent R V` (`phaseSymplectic R V`) is nondegenerate iff
`Module.Dual R V` separates points of `V`. -/
theorem BilinForm.nondegenerate_cotangent_iff :
    (PaperLib.LinearMap.BilinForm.cotangent R V).Nondegenerate ↔
      ∀ x : V, (∀ α : Module.Dual R V, α x = 0) → x = 0 := by
  refine ⟨fun hnd x hx ↦ (Prod.ext_iff.mp (hnd.1 (x, 0) fun y ↦ by simp [hx y.2])).1,
    fun hsep ↦ ⟨fun p hp ↦ Prod.ext (hsep p.1 fun β ↦ by simpa using hp (0, β))
      (LinearMap.ext fun w ↦ by simpa using hp (w, 0)), fun q hq ↦
      Prod.ext (hsep q.1 fun α ↦ by simpa using hq (0, α))
        (LinearMap.ext fun w ↦ by simpa using hq (w, 0))⟩⟩

/-- When `V` is projective, `PaperLib.LinearMap.BilinForm.cotangent R V` (`phaseSymplectic R V`)
is nondegenerate. -/
theorem BilinForm.nondegenerate_cotangent [Module.Projective R V] :
    (PaperLib.LinearMap.BilinForm.cotangent R V).Nondegenerate :=
  BilinForm.nondegenerate_cotangent_iff.mpr fun x ↦ (Module.forall_dual_apply_eq_zero_iff R x).mp

/-- `phaseMetric R V` is nondegenerate iff `Module.Dual R V` separates points of `V`. -/
theorem nondegenerate_phaseMetric_iff :
    (phaseMetric R V).Nondegenerate ↔ ∀ v : V, (∀ α : Module.Dual R V, α v = 0) → v = 0 := by
  refine ⟨fun hnd v hv ↦ (Prod.ext_iff.mp (hnd.1 (v, 0) fun y ↦ by simp [hv y.2])).1,
    fun hsep ↦ ⟨fun p hp ↦ Prod.ext (hsep p.1 fun β ↦ by simpa using hp (0, β))
      (LinearMap.ext fun w ↦ by simpa using hp (w, 0)), fun q hq ↦
      Prod.ext (hsep q.1 fun α ↦ by simpa using hq (0, α))
        (LinearMap.ext fun w ↦ by simpa using hq (w, 0))⟩⟩

/-- When `V` is projective, `phaseMetric R V` is nondegenerate. -/
theorem nondegenerate_phaseMetric [Module.Projective R V] : (phaseMetric R V).Nondegenerate :=
  nondegenerate_phaseMetric_iff.mpr fun v ↦ (Module.forall_dual_apply_eq_zero_iff R v).mp

theorem phaseParaComplex_comp_self :
    phaseParaComplex R V ∘ₗ phaseParaComplex R V = LinearMap.id := by ext <;> simp

theorem phaseMetric_phaseParaComplex_skew (x y : PhaseSpace R V) :
    phaseMetric R V (phaseParaComplex R V x) y +
      phaseMetric R V x (phaseParaComplex R V y) = 0 := by
  simp only [phaseMetric_apply, phaseParaComplex_apply, LinearMap.neg_apply]; ring

/-- `paraKahlerOmega (phaseMetric R V) (phaseParaComplex R V)` equals `phaseSymplectic R V`
(`PaperLib.LinearMap.BilinForm.cotangent R V`). -/
theorem paraKahlerOmega_phaseMetric_phaseParaComplex :
    paraKahlerOmega (phaseMetric R V) (phaseParaComplex R V) =
      PaperLib.LinearMap.BilinForm.cotangent R V :=
  LinearMap.ext₂ fun x y ↦ by
    simp only [paraKahlerOmega_apply, phaseMetric_apply, phaseParaComplex_apply,
      LinearMap.neg_apply, PaperLib.LinearMap.BilinForm.cotangent_apply]
    ring

/-- Under `2`-cancellativity on `R`, the `+1`-eigenspace of `phaseParaComplex R V` is
`PaperLib.LinearMap.BilinForm.cotangentZeroSection R V`. -/
theorem posEigenSubmodule_phaseParaComplex (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    posEigenSubmodule (phaseParaComplex R V) =
      PaperLib.LinearMap.BilinForm.cotangentZeroSection R V := by
  ext ⟨u, α⟩
  simp only [mem_posEigenSubmodule_iff,
    PaperLib.LinearMap.BilinForm.mem_cotangentZeroSection_iff,
    phaseParaComplex_apply, Prod.mk.injEq, true_and]
  refine ⟨fun hα ↦ LinearMap.ext fun v ↦ h2 ?_, fun hα ↦ by simp [hα]⟩
  dsimp only
  rw [LinearMap.zero_apply, smul_zero, two_nsmul]
  have hv := LinearMap.congr_fun hα v
  rw [LinearMap.neg_apply] at hv
  calc α v + α v = (-α v) + α v := by nth_rw 1 [← hv]
    _ = 0 := neg_add_cancel _

/-- When `2 • ·` is injective on `V`, `negEigenSubmodule (phaseParaComplex R V)` equals
`PaperLib.LinearMap.BilinForm.cotangentFiber R V`. -/
theorem negEigenSubmodule_phaseParaComplex_of_two_nsmul_injective
    (hV : Function.Injective (fun u : V ↦ 2 • u)) :
    negEigenSubmodule (phaseParaComplex R V) =
      PaperLib.LinearMap.BilinForm.cotangentFiber R V := by
  ext ⟨u, α⟩
  simp only [mem_negEigenSubmodule_iff, PaperLib.LinearMap.BilinForm.mem_cotangentFiber_iff,
    phaseParaComplex_apply, Prod.neg_mk, Prod.mk.injEq, and_true]
  refine ⟨fun hu ↦ hV ?_, fun hu ↦ by simp [hu]⟩
  dsimp only
  rw [smul_zero, two_nsmul]
  calc u + u = u + -u := by nth_rw 2 [hu]
    _ = 0 := add_neg_cancel _

/-- When `2` is invertible in `R`, `negEigenSubmodule (phaseParaComplex R V)` equals
`PaperLib.LinearMap.BilinForm.cotangentFiber R V`. -/
theorem negEigenSubmodule_phaseParaComplex [Invertible (2 : R)] :
    negEigenSubmodule (phaseParaComplex R V) =
      PaperLib.LinearMap.BilinForm.cotangentFiber R V :=
  negEigenSubmodule_phaseParaComplex_of_two_nsmul_injective (two_nsmul_inj_of_inv (R := R))

/-- When `V` is projective and `R` is `2`-cancellative,
`negEigenSubmodule (phaseParaComplex R V) = PaperLib.LinearMap.BilinForm.cotangentFiber R V`. -/
theorem negEigenSubmodule_phaseParaComplex_of_projective [Module.Projective R V]
    (h2 : Function.Injective (fun r : R ↦ 2 • r)) :
    negEigenSubmodule (phaseParaComplex R V) =
      PaperLib.LinearMap.BilinForm.cotangentFiber R V :=
  negEigenSubmodule_phaseParaComplex_of_two_nsmul_injective fun u v huv ↦ by
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff R (u - v)).mp fun α ↦ h2 ?_)
    dsimp only at huv ⊢
    rw [smul_zero, two_nsmul, ← map_add, ← two_nsmul, smul_sub, huv, sub_self, map_zero]

/-- On `PhaseSpace R V` with `bracket = 0` and `conn = 0`, `(phaseMetric R V,
phaseParaComplex R V)` is a para-Kähler Lie algebra whenever `V` is projective. -/
theorem isParaKahlerLieAlgebra_phaseSpace_zero [Module.Projective R V] :
    IsParaKahlerLieAlgebra
      (0 : PhaseSpace R V →ₗ[R] PhaseSpace R V →ₗ[R] PhaseSpace R V)
      (phaseMetric R V) 0 (phaseParaComplex R V) :=
  ⟨⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, isSymm_phaseMetric, nondegenerate_phaseMetric⟩,
    fun _ _ _ ↦ by simp, phaseParaComplex_comp_self, phaseMetric_phaseParaComplex_skew,
    fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩
end PhaseSpaceRing

section PhaseSpaceIdentification
variable {R G : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup G] [Module R G]
variable {bracket : G →ₗ[R] G →ₗ[R] G} {g : LinearMap.BilinForm R G}
  {conn : G →ₗ[R] G →ₗ[R] G} {K : Module.End R G}

/-- Given `[Invertible (2 : R)]` and `flatEquiv : G ≃ₗ[R] Module.Dual R G` representing `g`, any
para-Kähler Lie algebra `(G, g, K)` identifies with `PhaseSpace R (posEigenSubmodule K)`
preserving `g`, `paraKahlerOmega g K`, and `K`. -/
def IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y) :
    G ≃ₗ[R] PhaseSpace R (posEigenSubmodule K) :=
  let hsq : K ^ 2 = 1 := by
    ext x
    simpa [sq, mul_apply_eq_comp] using LinearMap.congr_fun h.comp_self x
  (Module.End.involutionEigenspaceEquiv hsq).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R (posEigenSubmodule K))
      (h.negEigenEquivDualPosOfFlat flatEquiv hflat))

@[simp] theorem IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat_symm_apply
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y)
    (p : PhaseSpace R (posEigenSubmodule K)) :
    (h.phaseSpaceEquivOfFlat flatEquiv hflat).symm p =
      (p.1 : G) + ((h.negEigenEquivDualPosOfFlat flatEquiv hflat).symm p.2 : G) :=
  rfl

/-- `phaseSpaceEquivOfFlat` is an isometry from `(G, g)` to
`(PhaseSpace R (posEigenSubmodule K), phaseMetric)`. -/
theorem IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat_metric
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y)
    (x y : G) :
    phaseMetric R (posEigenSubmodule K)
        (h.phaseSpaceEquivOfFlat flatEquiv hflat x)
        (h.phaseSpaceEquivOfFlat flatEquiv hflat y) = g x y := by
  obtain ⟨⟨u, α⟩, rfl⟩ := (h.phaseSpaceEquivOfFlat flatEquiv hflat).symm.surjective x
  obtain ⟨⟨v, β⟩, rfl⟩ := (h.phaseSpaceEquivOfFlat flatEquiv hflat).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [phaseMetric_apply, IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat_symm_apply]
  set u' := (h.negEigenEquivDualPosOfFlat flatEquiv hflat).symm α
  set v' := (h.negEigenEquivDualPosOfFlat flatEquiv hflat).symm β
  have h1 : α v = g u'.1 v.1 := by
    have hα := LinearMap.congr_fun
      (LinearEquiv.apply_symm_apply (h.negEigenEquivDualPosOfFlat flatEquiv hflat) α) v
    rw [IsParaKahlerLieAlgebra.negEigenEquivDualPosOfFlat_apply_apply] at hα
    exact hα.symm
  have h2 : β u = g v'.1 u.1 := by
    have hβ := LinearMap.congr_fun
      (LinearEquiv.apply_symm_apply (h.negEigenEquivDualPosOfFlat flatEquiv hflat) β) u
    rw [IsParaKahlerLieAlgebra.negEigenEquivDualPosOfFlat_apply_apply] at hβ
    exact hβ.symm
  have hpp : g u.1 v.1 = 0 :=
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
      (h.isIsotropic_metric_posEigenSubmodule (two_nsmul_inj_of_inv (R := R))) u.1 u.2 v.1 v.2
  have hnn : g u'.1 v'.1 = 0 :=
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp
      (h.isIsotropic_metric_negEigenSubmodule (two_nsmul_inj_of_inv (R := R))) u'.1 u'.2 v'.1 v'.2
  simp only [map_add, LinearMap.add_apply, hpp, hnn, zero_add, add_zero, h1, h2]
  rw [h.isSymm.eq u.1 v'.1, add_comm]

/-- `phaseSpaceEquivOfFlat` intertwines `K` with `phaseParaComplex`. -/
theorem IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat_paraComplex
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y)
    (x : G) :
    phaseParaComplex R (posEigenSubmodule K) (h.phaseSpaceEquivOfFlat flatEquiv hflat x) =
      h.phaseSpaceEquivOfFlat flatEquiv hflat (K x) := by
  obtain ⟨⟨u, α⟩, rfl⟩ := (h.phaseSpaceEquivOfFlat flatEquiv hflat).symm.surjective x
  apply (h.phaseSpaceEquivOfFlat flatEquiv hflat).symm.injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  simp only [phaseParaComplex_apply, IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat_symm_apply,
    map_neg, Submodule.coe_neg, map_add, mem_posEigenSubmodule_iff.mp u.2]
  set u' := (h.negEigenEquivDualPosOfFlat flatEquiv hflat).symm α
  rw [mem_negEigenSubmodule_iff.mp u'.2]

/-- `phaseSpaceEquivOfFlat` is a symplectomorphism from `(G, paraKahlerOmega g K)` to
`(PhaseSpace R (posEigenSubmodule K), phaseSymplectic)`. -/
theorem IsParaKahlerLieAlgebra.phaseSpaceEquivOfFlat_symplectic
    (h : IsParaKahlerLieAlgebra bracket g conn K)
    (flatEquiv : G ≃ₗ[R] Module.Dual R G) (hflat : ∀ x y : G, flatEquiv x y = g x y)
    (x y : G) :
    phaseSymplectic R (posEigenSubmodule K)
        (h.phaseSpaceEquivOfFlat flatEquiv hflat x)
        (h.phaseSpaceEquivOfFlat flatEquiv hflat y) = paraKahlerOmega g K x y := by
  change PaperLib.LinearMap.BilinForm.cotangent R (posEigenSubmodule K) _ _ = _
  rw [← paraKahlerOmega_phaseMetric_phaseParaComplex, paraKahlerOmega_apply,
    h.phaseSpaceEquivOfFlat_paraComplex, h.phaseSpaceEquivOfFlat_metric, paraKahlerOmega_apply]
end PhaseSpaceIdentification

section PhaseSpaceFiniteDim
variable {F G : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup G] [Module F G]
  [FiniteDimensional F G]

/-- Finite-dimensional phase-space identification `(G, g, Ω, K) ≃ Φ(G^1)` over a field of
characteristic `≠ 2`. -/
noncomputable def IsParaKahlerLieAlgebra.phaseSpaceEquiv {bracket : G →ₗ[F] G →ₗ[F] G}
    {g : LinearMap.BilinForm F G} {conn : G →ₗ[F] G →ₗ[F] G} {K : Module.End F G}
    (h : IsParaKahlerLieAlgebra bracket g conn K) :
    G ≃ₗ[F] PhaseSpace F (posEigenSubmodule K) :=
  h.phaseSpaceEquivOfFlat (g.toDual h.nondegenerate) (fun _ _ ↦ rfl)
end PhaseSpaceFiniteDim

/-! ### 2. Canonical Doubled Space `T(V) = V × V` and Comparison with `Φ(V)` -/

section DoubledSpaceSemiring
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The canonical neutral symmetric bilinear form
`doubleMetric ω (u, v) (w, z) = ω z u + ω v w` on `V × V`. -/
def doubleMetric (ω : LinearMap.BilinForm R V) : LinearMap.BilinForm R (V × V) :=
  ω.flip.compl₁₂ (LinearMap.fst R V V) (LinearMap.snd R V V) +
    ω.compl₁₂ (LinearMap.snd R V V) (LinearMap.fst R V V)

/-- Definitional unfolding of `LinearMap.doubleMetric`. -/
theorem doubleMetric_def (ω : LinearMap.BilinForm R V) :
    doubleMetric ω =
      ω.flip.compl₁₂ (LinearMap.fst R V V) (LinearMap.snd R V V) +
        ω.compl₁₂ (LinearMap.snd R V V) (LinearMap.fst R V V) := rfl

@[simp, grind =] theorem doubleMetric_apply (ω : LinearMap.BilinForm R V) (x y : V × V) :
    doubleMetric ω x y = ω y.2 x.1 + ω x.2 y.1 := rfl

/-- `doubleMetric ω` is symmetric for any bilinear form `ω`. -/
theorem isSymm_doubleMetric (ω : LinearMap.BilinForm R V) : (doubleMetric ω).IsSymm :=
  ⟨fun _ _ ↦ add_comm _ _⟩

/-- The canonical linear map `T(V) →ₗ[R] PhaseSpace R V` sending `(u, v) ↦ (u, ω v)`. -/
def doubleToPhaseSpace (ω : LinearMap.BilinForm R V) : (V × V) →ₗ[R] PhaseSpace R V :=
  LinearMap.prodMap LinearMap.id ω

/-- Definitional unfolding of `LinearMap.doubleToPhaseSpace`. -/
theorem doubleToPhaseSpace_def (ω : LinearMap.BilinForm R V) :
    doubleToPhaseSpace ω = LinearMap.prodMap LinearMap.id ω := rfl

@[simp, grind =] theorem doubleToPhaseSpace_apply (ω : LinearMap.BilinForm R V) (x : V × V) :
    doubleToPhaseSpace ω x = (x.1, ω x.2) := rfl

/-- `doubleToPhaseSpace ω` pulls back `phaseMetric R V` to `doubleMetric ω`. -/
theorem phaseMetric_doubleToPhaseSpace (ω : LinearMap.BilinForm R V) (x y : V × V) :
    phaseMetric R V (doubleToPhaseSpace ω x) (doubleToPhaseSpace ω y) = doubleMetric ω x y := by
  simp only [phaseMetric_apply, doubleToPhaseSpace_apply, doubleMetric_apply, add_comm]

/-- When `ω` is nondegenerate, `doubleMetric ω` is nondegenerate. -/
theorem nondegenerate_doubleMetric {ω : LinearMap.BilinForm R V} (hω : ω.Nondegenerate) :
    (doubleMetric ω).Nondegenerate :=
  ⟨fun x hx ↦ Prod.ext (hω.2 x.1 fun z ↦ by simpa using hx (0, z))
      (hω.1 x.2 fun w ↦ by simpa using hx (w, 0)),
    fun y hy ↦ Prod.ext (hω.2 y.1 fun z ↦ by simpa using hy (0, z))
      (hω.1 y.2 fun w ↦ by simpa using hy (w, 0))⟩
end DoubledSpaceSemiring

section DoubledSpaceRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The canonical alternating bilinear form
`doubleSymplectic ω (u, v) (w, z) = ω z u - ω v w` on `V × V`. -/
def doubleSymplectic (ω : LinearMap.BilinForm R V) : LinearMap.BilinForm R (V × V) :=
  ω.flip.compl₁₂ (LinearMap.fst R V V) (LinearMap.snd R V V) -
    ω.compl₁₂ (LinearMap.snd R V V) (LinearMap.fst R V V)

/-- Definitional unfolding of `LinearMap.doubleSymplectic`. -/
theorem doubleSymplectic_def (ω : LinearMap.BilinForm R V) :
    doubleSymplectic ω =
      ω.flip.compl₁₂ (LinearMap.fst R V V) (LinearMap.snd R V V) -
        ω.compl₁₂ (LinearMap.snd R V V) (LinearMap.fst R V V) := rfl

@[simp, grind =] theorem doubleSymplectic_apply (ω : LinearMap.BilinForm R V) (x y : V × V) :
    doubleSymplectic ω x y = ω y.2 x.1 - ω x.2 y.1 := rfl

/-- `doubleSymplectic ω` is alternating for any bilinear form `ω`. -/
theorem isAlt_doubleSymplectic (ω : LinearMap.BilinForm R V) : (doubleSymplectic ω).IsAlt :=
  fun _ ↦ sub_self _

/-- When `ω` is nondegenerate, `doubleSymplectic ω` is nondegenerate. -/
theorem nondegenerate_doubleSymplectic {ω : LinearMap.BilinForm R V} (hω : ω.Nondegenerate) :
    (doubleSymplectic ω).Nondegenerate := by
  have hsep : (doubleSymplectic ω).SeparatingLeft := fun x hx ↦ Prod.ext
    (hω.2 x.1 fun z ↦ by simpa using hx (0, z))
    (hω.1 x.2 fun w ↦ by have h := hx (w, 0); simpa using h)
  refine ⟨hsep, fun y hy ↦ hsep y fun x ↦ ?_⟩
  have h0 : ω y.2 x.1 - ω x.2 y.1 = 0 := hy x
  rw [doubleSymplectic_apply, sub_eq_zero]
  exact (sub_eq_zero.mp h0).symm

variable (R V)

/-- The canonical para-complex involution `K₁(u, v) = (u, -v)` on `V × V`. -/
def doubleParaComplex : Module.End R (V × V) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- Definitional unfolding of `LinearMap.doubleParaComplex`. -/
theorem doubleParaComplex_def :
    doubleParaComplex R V = LinearMap.prodMap LinearMap.id (-LinearMap.id) := rfl

@[simp, grind =] theorem doubleParaComplex_apply (x : V × V) :
    doubleParaComplex R V x = (x.1, -x.2) := rfl

/-- The canonical complex endomorphism `J₁(u, v) = (-v, u)` on `V × V`. -/
def doubleComplex : Module.End R (V × V) := (-LinearMap.snd R V V).prod (LinearMap.fst R V V)

/-- Definitional unfolding of `LinearMap.doubleComplex`. -/
theorem doubleComplex_def :
    doubleComplex R V = (-LinearMap.snd R V V).prod (LinearMap.fst R V V) := rfl

@[simp, grind =] theorem doubleComplex_apply (x : V × V) :
    doubleComplex R V x = (-x.2, x.1) := rfl

variable {R V}

theorem doubleParaComplex_comp_self :
    doubleParaComplex R V ∘ₗ doubleParaComplex R V = LinearMap.id := by ext <;> simp

theorem doubleComplex_comp_self :
    doubleComplex R V ∘ₗ doubleComplex R V = -LinearMap.id := by ext <;> simp

theorem doubleComplex_comp_doubleParaComplex :
    doubleComplex R V ∘ₗ doubleParaComplex R V =
      -(doubleParaComplex R V ∘ₗ doubleComplex R V) := by ext <;> simp

/-- `paraKahlerOmega (doubleMetric ω) (doubleParaComplex R V)` equals `doubleSymplectic ω`. -/
theorem paraKahlerOmega_doubleMetric_doubleParaComplex (ω : LinearMap.BilinForm R V) :
    paraKahlerOmega (doubleMetric ω) (doubleParaComplex R V) = doubleSymplectic ω :=
  LinearMap.ext₂ fun x y ↦ by
    simp only [paraKahlerOmega_apply, doubleMetric_apply, doubleParaComplex_apply,
      doubleSymplectic_apply, map_neg, LinearMap.neg_apply, sub_eq_add_neg]

theorem doubleMetric_doubleParaComplex_skew (ω : LinearMap.BilinForm R V) (x y : V × V) :
    doubleMetric ω (doubleParaComplex R V x) y +
      doubleMetric ω x (doubleParaComplex R V y) = 0 := by
  simp only [doubleMetric_apply, doubleParaComplex_apply, map_neg, LinearMap.neg_apply]; abel

theorem doubleMetric_doubleComplex_skew {ω : LinearMap.BilinForm R V} (hω : ω.IsAlt)
    (x y : V × V) :
    doubleMetric ω (doubleComplex R V x) y + doubleMetric ω x (doubleComplex R V y) = 0 := by
  simp only [doubleMetric_apply, doubleComplex_apply, map_neg]
  have h1 : ω x.1 y.1 + ω y.1 x.1 = 0 := by rw [← hω.neg_eq x.1 y.1, add_neg_cancel]
  have h2 : ω x.2 y.2 + ω y.2 x.2 = 0 := by rw [← hω.neg_eq x.2 y.2, add_neg_cancel]
  linear_combination h1 - h2

/-- `doubleToPhaseSpace ω` pulls back `phaseSymplectic R V` to `doubleSymplectic ω`. -/
theorem phaseSymplectic_doubleToPhaseSpace (ω : LinearMap.BilinForm R V) (x y : V × V) :
    phaseSymplectic R V (doubleToPhaseSpace ω x) (doubleToPhaseSpace ω y) =
      doubleSymplectic ω x y := by
  simp only [PaperLib.LinearMap.BilinForm.cotangent_apply, doubleToPhaseSpace_apply,
    doubleSymplectic_apply]

/-- `doubleToPhaseSpace ω` intertwines `doubleParaComplex R V` with `phaseParaComplex R V`. -/
theorem phaseParaComplex_doubleToPhaseSpace (ω : LinearMap.BilinForm R V) (x : V × V) :
    phaseParaComplex R V (doubleToPhaseSpace ω x) =
      doubleToPhaseSpace ω (doubleParaComplex R V x) := by
  simp only [phaseParaComplex_apply, doubleToPhaseSpace_apply, doubleParaComplex_apply, map_neg]

/-- When `ω` is represented by `flat : V ≃ₗ[R] Module.Dual R V`, `doubleToPhaseSpace ω` promotes
to an `R`-linear equivalence `(V × V) ≃ₗ[R] PhaseSpace R V`. -/
def doubleToPhaseSpaceEquiv (ω : LinearMap.BilinForm R V)
    (flat : V ≃ₗ[R] Module.Dual R V) (hflat : ∀ x y : V, flat x y = ω x y) :
    (V × V) ≃ₗ[R] PhaseSpace R V where
  toFun x := (x.1, ω x.2)
  invFun p := (p.1, flat.symm p.2)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv x := Prod.ext rfl (by
    change flat.symm (ω x.2) = x.2
    have hfx : flat x.2 = ω x.2 := LinearMap.ext fun y ↦ hflat x.2 y
    rw [← hfx, LinearEquiv.symm_apply_apply])
  right_inv p := Prod.ext rfl (LinearMap.ext fun y ↦ by
    change ω (flat.symm p.2) y = p.2 y
    rw [← hflat, LinearEquiv.apply_symm_apply])

@[simp, grind =] theorem doubleToPhaseSpaceEquiv_apply (ω : LinearMap.BilinForm R V)
    (flat : V ≃ₗ[R] Module.Dual R V) (hflat : ∀ x y : V, flat x y = ω x y) (x : V × V) :
    doubleToPhaseSpaceEquiv ω flat hflat x = (x.1, ω x.2) := rfl

@[simp, grind =] theorem doubleToPhaseSpaceEquiv_symm_apply (ω : LinearMap.BilinForm R V)
    (flat : V ≃ₗ[R] Module.Dual R V) (hflat : ∀ x y : V, flat x y = ω x y)
    (p : PhaseSpace R V) :
    (doubleToPhaseSpaceEquiv ω flat hflat).symm p = (p.1, flat.symm p.2) := rfl

theorem phaseMetric_doubleToPhaseSpaceEquiv (ω : LinearMap.BilinForm R V)
    (flat : V ≃ₗ[R] Module.Dual R V) (hflat : ∀ x y : V, flat x y = ω x y) (x y : V × V) :
    phaseMetric R V (doubleToPhaseSpaceEquiv ω flat hflat x)
        (doubleToPhaseSpaceEquiv ω flat hflat y) = doubleMetric ω x y :=
  phaseMetric_doubleToPhaseSpace ω x y

theorem phaseSymplectic_doubleToPhaseSpaceEquiv (ω : LinearMap.BilinForm R V)
    (flat : V ≃ₗ[R] Module.Dual R V) (hflat : ∀ x y : V, flat x y = ω x y) (x y : V × V) :
    phaseSymplectic R V (doubleToPhaseSpaceEquiv ω flat hflat x)
        (doubleToPhaseSpaceEquiv ω flat hflat y) = doubleSymplectic ω x y :=
  phaseSymplectic_doubleToPhaseSpace ω x y

theorem phaseParaComplex_doubleToPhaseSpaceEquiv (ω : LinearMap.BilinForm R V)
    (flat : V ≃ₗ[R] Module.Dual R V) (hflat : ∀ x y : V, flat x y = ω x y) (x : V × V) :
    phaseParaComplex R V (doubleToPhaseSpaceEquiv ω flat hflat x) =
      doubleToPhaseSpaceEquiv ω flat hflat (doubleParaComplex R V x) :=
  phaseParaComplex_doubleToPhaseSpace ω x

/-- On `V × V` with abelian bracket `0` and connection `0`,
`(doubleMetric ω, doubleParaComplex R V)` is a para-Kähler Lie algebra whenever `ω` is
nondegenerate. -/
theorem isParaKahlerLieAlgebra_doubleSpace_zero {ω : LinearMap.BilinForm R V}
    (hω : ω.Nondegenerate) :
    IsParaKahlerLieAlgebra (0 : (V × V) →ₗ[R] (V × V) →ₗ[R] (V × V))
      (doubleMetric ω) 0 (doubleParaComplex R V) :=
  ⟨⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, isSymm_doubleMetric ω, nondegenerate_doubleMetric hω⟩,
    fun _ _ _ ↦ by simp, doubleParaComplex_comp_self, doubleMetric_doubleParaComplex_skew ω,
    fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩

/-- On `V × V` with abelian bracket `0` and connection `0`, `(doubleMetric ω, doubleParaComplex R V,
doubleComplex R V)` is a hyper-para-Kähler Lie algebra whenever `ω` is alternating and
nondegenerate. -/
theorem isHyperParaKahlerLieAlgebra_doubleSpace_zero {ω : LinearMap.BilinForm R V}
    (hωa : ω.IsAlt) (hωnd : ω.Nondegenerate) :
    IsHyperParaKahlerLieAlgebra (0 : (V × V) →ₗ[R] (V × V) →ₗ[R] (V × V))
      (doubleMetric ω) 0 (doubleParaComplex R V) (doubleComplex R V) :=
  ⟨isParaKahlerLieAlgebra_doubleSpace_zero hωnd, doubleComplex_comp_self,
    doubleComplex_comp_doubleParaComplex, doubleMetric_doubleComplex_skew hωa,
    fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩
end DoubledSpaceRing

section DoubledSpaceFiniteDim
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Over a finite-dimensional vector space, any nondegenerate `ω` yields an equivalence
`(V × V) ≃ₗ[F] PhaseSpace F V`. -/
noncomputable def doubleToPhaseSpaceEquivOfNondegenerate {ω : LinearMap.BilinForm F V}
    (hω : ω.Nondegenerate) : (V × V) ≃ₗ[F] PhaseSpace F V :=
  doubleToPhaseSpaceEquiv ω (ω.toDual hω) (fun _ _ ↦ rfl)
end DoubledSpaceFiniteDim

/-! ### 3. Transport along `LinearEquiv` -/

section Transport
variable {R G₁ G₂ : Type*} [CommRing R] [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup G₂] [Module R G₂]

/-- Transport of `IsParaKahlerLieAlgebra` along an intertwining `R`-linear equivalence
`e : G₁ ≃ₗ[R] G₂`. -/
theorem IsParaKahlerLieAlgebra.ofLinearEquiv
    {bracket₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {g₁ : LinearMap.BilinForm R G₁}
    {conn₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {K₁ : Module.End R G₁}
    {bracket₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {g₂ : LinearMap.BilinForm R G₂}
    {conn₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {K₂ : Module.End R G₂}
    (e : G₁ ≃ₗ[R] G₂)
    (hbr : ∀ u v : G₁, e (bracket₁ u v) = bracket₂ (e u) (e v))
    (hg : ∀ u v : G₁, g₁ u v = g₂ (e u) (e v))
    (hconn : ∀ u v : G₁, e (conn₁ u v) = conn₂ (e u) (e v))
    (hK : ∀ u : G₁, e (K₁ u) = K₂ (e u))
    (h₂ : IsParaKahlerLieAlgebra bracket₂ g₂ conn₂ K₂) :
    IsParaKahlerLieAlgebra bracket₁ g₁ conn₁ K₁ := by
  refine ⟨⟨⟨fun u ↦ e.injective ?_, fun u v w ↦ e.injective ?_⟩,
      ⟨fun u v ↦ ?_⟩, ⟨fun u hu ↦ e.injective ?_, fun v hv ↦ e.injective ?_⟩⟩,
      fun u v w ↦ ?_, ?_, fun u v ↦ ?_, fun u v ↦ e.injective ?_⟩
  · rw [hbr, map_zero, h₂.isLieBracket.1 (e u)]
  · simp only [cyclicSum_apply, map_add, hbr, map_zero]
    exact (isLieBracket_iff.mp h₂.isLieBracket).2 (e u) (e v) (e w)
  · rw [hg u v, hg v u, h₂.isSymm.eq (e u) (e v)]
  · rw [map_zero]
    refine h₂.nondegenerate.1 (e u) fun w ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective w; rw [← hg u v, hu v]
  · rw [map_zero]
    refine h₂.nondegenerate.2 (e v) fun w ↦ ?_
    obtain ⟨u, rfl⟩ := e.surjective w; rw [← hg u v, hv u]
  · simp only [hg, hbr, hconn, koszulForm_apply]; exact h₂.2.1 (e u) (e v) (e w)
  · ext u; apply e.injective
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hK, h₂.apply_apply]
  · rw [hg (K₁ u) v, hg u (K₁ v), hK u, hK v, h₂.skew_metric (e u) (e v)]
  · rw [hconn u (K₁ v), hK v, hK (conn₁ u v), hconn u v, h₂.leftMul_comm (e u) (e v)]

/-- `IsParaKahlerLieAlgebra` is preserved and reflected by an intertwining equivalence. -/
theorem isParaKahlerLieAlgebra_iff_of_linearEquiv
    {bracket₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {g₁ : LinearMap.BilinForm R G₁}
    {conn₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {K₁ : Module.End R G₁}
    {bracket₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {g₂ : LinearMap.BilinForm R G₂}
    {conn₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {K₂ : Module.End R G₂}
    (e : G₁ ≃ₗ[R] G₂)
    (hbr : ∀ u v : G₁, e (bracket₁ u v) = bracket₂ (e u) (e v))
    (hg : ∀ u v : G₁, g₁ u v = g₂ (e u) (e v))
    (hconn : ∀ u v : G₁, e (conn₁ u v) = conn₂ (e u) (e v))
    (hK : ∀ u : G₁, e (K₁ u) = K₂ (e u)) :
    IsParaKahlerLieAlgebra bracket₁ g₁ conn₁ K₁ ↔
      IsParaKahlerLieAlgebra bracket₂ g₂ conn₂ K₂ :=
  ⟨fun h₁ ↦ h₁.ofLinearEquiv e.symm
      (fun u v ↦ e.injective (by rw [e.apply_symm_apply, hbr, e.apply_symm_apply,
        e.apply_symm_apply]))
      (fun u v ↦ by rw [hg, e.apply_symm_apply, e.apply_symm_apply])
      (fun u v ↦ e.injective (by rw [e.apply_symm_apply, hconn, e.apply_symm_apply,
        e.apply_symm_apply]))
      (fun u ↦ e.injective (by rw [e.apply_symm_apply, hK, e.apply_symm_apply])),
    fun h₂ ↦ h₂.ofLinearEquiv e hbr hg hconn hK⟩

/-- Pullback of a para-Kähler Lie algebra along `e : G₁ ≃ₗ[R] G₂`. -/
theorem IsParaKahlerLieAlgebra.pullback (e : G₁ ≃ₗ[R] G₂)
    {bracket₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {g₂ : LinearMap.BilinForm R G₂}
    {conn₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {K₂ : Module.End R G₂}
    (h₂ : IsParaKahlerLieAlgebra bracket₂ g₂ conn₂ K₂) :
    IsParaKahlerLieAlgebra
      ((bracket₂.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap)
      (g₂.compl₁₂ e.toLinearMap e.toLinearMap)
      ((conn₂.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap)
      (e.symm.toLinearMap ∘ₗ K₂ ∘ₗ e.toLinearMap) :=
  h₂.ofLinearEquiv e (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ ↦ by simp)

/-- Transport of `IsHyperParaKahlerLieAlgebra` along an intertwining `R`-linear equivalence
`e : G₁ ≃ₗ[R] G₂`. -/
theorem IsHyperParaKahlerLieAlgebra.ofLinearEquiv
    {bracket₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {g₁ : LinearMap.BilinForm R G₁}
    {conn₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {K₁ J₁ : Module.End R G₁}
    {bracket₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {g₂ : LinearMap.BilinForm R G₂}
    {conn₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {K₂ J₂ : Module.End R G₂}
    (e : G₁ ≃ₗ[R] G₂)
    (hbr : ∀ u v : G₁, e (bracket₁ u v) = bracket₂ (e u) (e v))
    (hg : ∀ u v : G₁, g₁ u v = g₂ (e u) (e v))
    (hconn : ∀ u v : G₁, e (conn₁ u v) = conn₂ (e u) (e v))
    (hK : ∀ u : G₁, e (K₁ u) = K₂ (e u)) (hJ : ∀ u : G₁, e (J₁ u) = J₂ (e u))
    (h₂ : IsHyperParaKahlerLieAlgebra bracket₂ g₂ conn₂ K₂ J₂) :
    IsHyperParaKahlerLieAlgebra bracket₁ g₁ conn₁ K₁ J₁ := by
  refine ⟨h₂.isParaKahler.ofLinearEquiv e hbr hg hconn hK, ?_, ?_, fun u v ↦ ?_,
      fun u v ↦ e.injective ?_⟩
  · ext u; apply e.injective
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, hJ, map_neg,
      h₂.apply_J_apply]
  · ext u; apply e.injective
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hJ, hK, map_neg]
    exact LinearMap.congr_fun h₂.J_comp_K (e u)
  · rw [hg (J₁ u) v, hg u (J₁ v), hJ u, hJ v, h₂.skew_J (e u) (e v)]
  · rw [hconn u (J₁ v), hJ v, hJ (conn₁ u v), hconn u v, h₂.leftMul_comm_J (e u) (e v)]

/-- `IsHyperParaKahlerLieAlgebra` is preserved and reflected by an intertwining equivalence. -/
theorem isHyperParaKahlerLieAlgebra_iff_of_linearEquiv
    {bracket₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {g₁ : LinearMap.BilinForm R G₁}
    {conn₁ : G₁ →ₗ[R] G₁ →ₗ[R] G₁} {K₁ J₁ : Module.End R G₁}
    {bracket₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {g₂ : LinearMap.BilinForm R G₂}
    {conn₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {K₂ J₂ : Module.End R G₂}
    (e : G₁ ≃ₗ[R] G₂)
    (hbr : ∀ u v : G₁, e (bracket₁ u v) = bracket₂ (e u) (e v))
    (hg : ∀ u v : G₁, g₁ u v = g₂ (e u) (e v))
    (hconn : ∀ u v : G₁, e (conn₁ u v) = conn₂ (e u) (e v))
    (hK : ∀ u : G₁, e (K₁ u) = K₂ (e u)) (hJ : ∀ u : G₁, e (J₁ u) = J₂ (e u)) :
    IsHyperParaKahlerLieAlgebra bracket₁ g₁ conn₁ K₁ J₁ ↔
      IsHyperParaKahlerLieAlgebra bracket₂ g₂ conn₂ K₂ J₂ :=
  ⟨fun h₁ ↦ h₁.ofLinearEquiv e.symm
      (fun u v ↦ e.injective (by rw [e.apply_symm_apply, hbr, e.apply_symm_apply,
        e.apply_symm_apply]))
      (fun u v ↦ by rw [hg, e.apply_symm_apply, e.apply_symm_apply])
      (fun u v ↦ e.injective (by rw [e.apply_symm_apply, hconn, e.apply_symm_apply,
        e.apply_symm_apply]))
      (fun u ↦ e.injective (by rw [e.apply_symm_apply, hK, e.apply_symm_apply]))
      (fun u ↦ e.injective (by rw [e.apply_symm_apply, hJ, e.apply_symm_apply])),
    fun h₂ ↦ h₂.ofLinearEquiv e hbr hg hconn hK hJ⟩

/-- Pullback of a hyper-para-Kähler Lie algebra along `e : G₁ ≃ₗ[R] G₂`. -/
theorem IsHyperParaKahlerLieAlgebra.pullback (e : G₁ ≃ₗ[R] G₂)
    {bracket₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {g₂ : LinearMap.BilinForm R G₂}
    {conn₂ : G₂ →ₗ[R] G₂ →ₗ[R] G₂} {K₂ J₂ : Module.End R G₂}
    (h₂ : IsHyperParaKahlerLieAlgebra bracket₂ g₂ conn₂ K₂ J₂) :
    IsHyperParaKahlerLieAlgebra
      ((bracket₂.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap)
      (g₂.compl₁₂ e.toLinearMap e.toLinearMap)
      ((conn₂.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap)
      (e.symm.toLinearMap ∘ₗ K₂ ∘ₗ e.toLinearMap)
      (e.symm.toLinearMap ∘ₗ J₂ ∘ₗ e.toLinearMap) :=
  h₂.ofLinearEquiv e (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
end Transport

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Positive and negative `[Nontrivial]` witnesses for `IsParaKahlerLieAlgebra` on `PhaseSpace R R`
and `R × R`. -/
theorem paraKahlerWitness [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    IsParaKahlerLieAlgebra
        (0 : PhaseSpace R R →ₗ[R] PhaseSpace R R →ₗ[R] PhaseSpace R R)
        (phaseMetric R R) 0 (phaseParaComplex R R) ∧
      IsParaKahlerLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
        (stdHyperbolicForm R) 0 (stdParaComplexEnd R) ∧
      ¬ IsParaKahlerLieAlgebra
        (0 : PhaseSpace R R →ₗ[R] PhaseSpace R R →ₗ[R] PhaseSpace R R)
        0 0 (phaseParaComplex R R) ∧
      ¬ IsParaKahlerLieAlgebra
        (0 : PhaseSpace R R →ₗ[R] PhaseSpace R R →ₗ[R] PhaseSpace R R)
        (phaseMetric R R) 0 0 ∧
      ¬ IsParaKahlerLieAlgebra
        (0 : PhaseSpace R R →ₗ[R] PhaseSpace R R →ₗ[R] PhaseSpace R R)
        (phaseMetric R R) 0 LinearMap.id := by
  have hprod : IsParaKahlerLieAlgebra (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R))
      (stdHyperbolicForm R) 0 (stdParaComplexEnd R) := by
    refine ⟨⟨⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, isSymm_stdHyperbolicForm R,
        nondegenerate_stdHyperbolicForm R⟩, fun _ _ _ ↦ by simp,
      LinearMap.ext fun p ↦ by ext <;> simp, fun u v ↦ ?_,
      fun _ _ ↦ by simp only [LinearMap.zero_apply, map_zero]⟩
    simp only [stdHyperbolicForm_apply, stdParaComplexEnd_apply]; ring
  refine ⟨isParaKahlerLieAlgebra_phaseSpace_zero, hprod,
    fun h ↦ LinearMap.BilinForm.not_nondegenerate_zero R (PhaseSpace R R) h.nondegenerate, ?_, ?_⟩
  · intro h
    have h0 := congrArg Prod.fst (LinearMap.congr_fun h.comp_self ((1 : R), (0 : Module.Dual R R)))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.id_apply, Prod.fst_zero] at h0
    exact zero_ne_one h0
  · intro h
    have hsk := h.skew_metric ((1 : R), (0 : Module.Dual R R)) ((0 : R), LinearMap.id)
    simp only [LinearMap.id_apply, phaseMetric_apply, LinearMap.zero_apply, zero_add] at hsk
    exact h2 (by linear_combination hsk)

/-- Positive and negative `[Nontrivial]` witnesses for `IsHyperParaKahlerLieAlgebra` on the
doubled space `(R × R) × (R × R)`. -/
theorem hyperParaKahlerWitness [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    IsHyperParaKahlerLieAlgebra
        (0 : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)))
        (doubleMetric (stdSymplecticForm R)) 0
        (doubleParaComplex R (R × R)) (doubleComplex R (R × R)) ∧
      ¬ IsHyperParaKahlerLieAlgebra
        (0 : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)))
        (doubleMetric (stdSymplecticForm R)) 0 (doubleParaComplex R (R × R)) 0 ∧
      ¬ IsHyperParaKahlerLieAlgebra
        (0 : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)))
        (doubleMetric (stdSymplecticForm R)) 0 (doubleParaComplex R (R × R)) LinearMap.id ∧
      ¬ IsHyperParaKahlerLieAlgebra
        (0 : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)))
        (doubleMetric (stdSymplecticForm R)) 0 LinearMap.id (doubleComplex R (R × R)) := by
  refine ⟨isHyperParaKahlerLieAlgebra_doubleSpace_zero (isAlt_stdSymplecticForm R)
      (nondegenerate_stdSymplecticForm R), ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : (R × R) × (R × R) ↦ p.1.1)
      (LinearMap.congr_fun h.comp_J_self ((1, 0), (0, 0)))
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.id_apply,
      Prod.fst_zero, Prod.fst_neg] at h0
    exact one_ne_zero (neg_eq_zero.mp h0.symm)
  · intro h
    have h0 := congrArg (fun p : (R × R) × (R × R) ↦ p.1.1)
      (LinearMap.congr_fun h.comp_J_self ((1, 0), (0, 0)))
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, Prod.fst_neg] at h0
    exact h2 (by linear_combination h0)
  · intro h
    have hsk := h.isParaKahler.skew_metric ((1, 0), (0, 0)) ((0, 0), (0, 1))
    simp only [LinearMap.id_apply, doubleMetric_apply, stdSymplecticForm_apply, mul_zero,
      mul_one, sub_zero, add_zero, zero_sub] at hsk
    exact h2 (by linear_combination -hsk)
end Witnesses

end LinearMap
