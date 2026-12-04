module

public import PaperLib.RepresentationTheory.LocallyAnalytic.BorelWeil.ParabolicInd
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Transitivity

import TauCeti.RepresentationTheory.Coinduced

/-!
# Unnormalized Parabolic Frobenius Reciprocity and Weyl Intertwining for $\mathrm{GL}_2$

This module establishes unnormalized parabolic Frobenius reciprocity for algebraic coinduction,
identifies the upper and opposite unipotent kernels on $\mathrm{GL}_2(K)$, and constructs the Weyl
involution intertwining isomorphism between opposite and upper Borel coinductions:

1. **Parabolic Frobenius reciprocity**: `Representation.parabolicCoindFrobeniusEquiv` identifies
   $\mathrm{Hom}_{E[G]}(\rho, \mathrm{Coind}_P^G(\sigma \circ \pi)) \simeq_E
   \mathrm{Hom}_{E[M]}(V_N, \sigma)$ via `Representation.jacquet`.
2. **$\mathrm{GL}_2(K)$ Borel specializations**: `Representation.unipotentRad_gl2Borel_eq` and
   `Representation.unipotentRad_oppBorel_eq` identify the unipotent kernels with
   `Matrix.GeneralLinearGroup.upperUnipotentSubgroup` and
   `Matrix.GeneralLinearGroup.oppUnipotentSubgroup`, specializing Frobenius reciprocity to
   `Representation.gl2BorelAlgIndFrobeniusEquiv` and `Representation.oppBorelAlgIndFrobeniusEquiv`.
3. **Weyl involution intertwining**: left multiplication by `TauCeti.GL2WeylElement K` gives the
   $\mathrm{GL}_2(K)$-representation equivalences `Representation.oppBorelAlgIndWeylEquiv` and
   `Representation.oppBorelAlgIndTwistedWeylEquiv`.

## Main declarations

* `Representation.parabolicCoindFrobeniusEquiv`
* `Representation.unipotentRad_gl2Borel_eq`, `Representation.unipotentRad_oppBorel_eq`
* `Representation.gl2BorelAlgIndFrobeniusEquiv`, `Representation.oppBorelAlgIndFrobeniusEquiv`
* `Representation.oppBorelAlgIndWeylEquiv`, `Representation.oppBorelAlgIndTwistedWeylEquiv`
-/

public section

namespace Representation

/-! ### Unnormalized parabolic Frobenius reciprocity and $\mathrm{GL}_2(K)$ specializations -/

section ParabolicCoindFrobenius

variable {E G M V W : Type*} [CommRing E] [Group G] [Group M]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

private noncomputable def parabolicCoindFrobeniusForward (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) {ρ : Representation E G V} {σ : Representation E M W}
    (Φ : ρ.IntertwiningMap (coind P.subtype (σ.comp π))) :
    (jacquet P π hπ 1 ρ).IntertwiningMap σ where
  toLinearMap :=
    Coinvariants.lift (ρ.comp (unipotentRad P π).subtype)
      { toFun v := (Φ v : G → W) 1
        map_add' _ _ := by simp only [map_add]; rfl
        map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]; rfl }
      fun n ↦ LinearMap.ext fun v ↦ by
        obtain ⟨hnP, hπn⟩ := mem_unipotentRad_iff.mp n.2
        have h1 := congrFun (congrArg Subtype.val
          (IntertwiningMap.isIntertwining _ _ Φ (n : G) v)) 1
        rw [coind_apply_coe_apply, one_mul] at h1
        have h2 := (Φ v).2 ⟨(n : G), hnP⟩ 1
        simp only [Subgroup.coe_subtype, mul_one, MonoidHom.comp_apply, hπn, map_one,
          one_apply_eq_self] at h2
        exact h1.trans h2
  isIntertwining' m := by
    obtain ⟨p, rfl⟩ := hπ m
    apply Coinvariants.hom_ext
    ext v
    simp only [LinearMap.comp_apply, jacquet_apply_mk, MonoidHom.one_apply, inv_one, one_smul,
      Coinvariants.lift_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := congrFun (congrArg Subtype.val
      (IntertwiningMap.isIntertwining _ _ Φ (p : G) v)) 1
    rw [coind_apply_coe_apply, one_mul] at h1
    have h2 := (Φ v).2 p 1
    simp only [Subgroup.coe_subtype, mul_one, MonoidHom.comp_apply] at h2
    exact h1.trans h2

private noncomputable def parabolicCoindFrobeniusBackward (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) {ρ : Representation E G V} {σ : Representation E M W}
    (φ : (jacquet P π hπ 1 ρ).IntertwiningMap σ) :
    ρ.IntertwiningMap (coind P.subtype (σ.comp π)) where
  toLinearMap :=
    { toFun v :=
        ⟨fun g ↦ φ (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ g v)), fun p g ↦ by
          have hact : Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ ((p : G) * g) v) =
              jacquet P π hπ 1 ρ (π p)
                (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ g v)) := by
            rw [map_mul, mul_apply_eq_comp, jacquet_apply_mk, MonoidHom.one_apply, inv_one,
              one_smul]
          change φ (Coinvariants.mk _ (ρ ((p : G) * g) v)) =
            σ (π p) (φ (Coinvariants.mk _ (ρ g v)))
          rw [hact, IntertwiningMap.isIntertwining _ _ φ]⟩
      map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp only [map_add]; rfl)
      map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp only [map_smul]; rfl) }
  isIntertwining' h := by
    ext v g
    change φ (Coinvariants.mk _ (ρ g (ρ h v))) = φ (Coinvariants.mk _ (ρ (g * h) v))
    rw [map_mul, mul_apply_eq_comp]

/-- **Parabolic Frobenius reciprocity**: for a subgroup $P \le G$, a surjective group homomorphism
$\pi : P \to M$ with kernel $N = \mathrm{unipotentRad}\,P\,\pi$, an $E$-linear $G$-representation
$\rho$, and an $E$-linear $M$-representation $\sigma$, evaluation at $1 \in G$ defines a canonical
$E$-linear isomorphism $\mathrm{Hom}_{E[G]}(\rho, \mathrm{Coind}_P^G(\sigma \circ \pi)) \simeq_E
\mathrm{Hom}_{E[M]}(V_N, \sigma)$. -/
noncomputable def parabolicCoindFrobeniusEquiv (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (ρ : Representation E G V) (σ : Representation E M W) :
    ρ.IntertwiningMap (coind P.subtype (σ.comp π)) ≃ₗ[E]
      (jacquet P π hπ 1 ρ).IntertwiningMap σ where
  toFun := parabolicCoindFrobeniusForward P π hπ
  map_add' _ _ := by apply IntertwiningMap.ext; apply Coinvariants.hom_ext; ext; rfl
  map_smul' _ _ := by apply IntertwiningMap.ext; apply Coinvariants.hom_ext; ext; rfl
  invFun := parabolicCoindFrobeniusBackward P π hπ
  left_inv Φ := by
    apply IntertwiningMap.ext
    ext v g
    have h1 := congrFun (congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ Φ g v)) 1
    rw [coind_apply_coe_apply, one_mul] at h1
    exact h1
  right_inv φ := by
    apply IntertwiningMap.ext; apply Coinvariants.hom_ext; ext v
    change φ (Coinvariants.mk _ (ρ 1 v)) = φ (Coinvariants.mk _ v)
    rw [map_one, one_apply_eq_self]

@[simp, grind =]
theorem parabolicCoindFrobeniusEquiv_apply_mk (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (ρ : Representation E G V) (σ : Representation E M W)
    (Φ : ρ.IntertwiningMap (coind P.subtype (σ.comp π))) (v : V) :
    parabolicCoindFrobeniusEquiv P π hπ ρ σ Φ
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v) =
      (Φ v : G → W) 1 := by
  rfl

@[simp, grind =]
theorem coe_parabolicCoindFrobeniusEquiv_symm_apply (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (ρ : Representation E G V) (σ : Representation E M W)
    (φ : (jacquet P π hπ 1 ρ).IntertwiningMap σ) (v : V) (g : G) :
    ((parabolicCoindFrobeniusEquiv P π hπ ρ σ).symm φ v : G → W) g =
      φ (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ g v)) := by
  rfl

end ParabolicCoindFrobenius

section GL2ParabolicFrobenius

variable {E K V : Type*} [CommRing E] [CommRing K] [AddCommGroup V] [Module E V]

/-- The unipotent kernel `unipotentRad (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag` coincides with
the upper unipotent radical `Matrix.GeneralLinearGroup.upperUnipotentSubgroup K`. -/
theorem unipotentRad_gl2Borel_eq :
    unipotentRad (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag =
      Matrix.GeneralLinearGroup.upperUnipotentSubgroup K := by
  ext g
  rw [mem_unipotentRad_iff, Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff]
  refine ⟨fun ⟨hg, hker⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (TauCeti.GL2Borel.mem_ker_diag_iff ⟨g, hg⟩).mp (MonoidHom.mem_ker.mpr hker)
    refine ⟨x, ?_⟩
    simpa [TauCeti.GL2Borel.coe_unipotentHom] using (congrArg Subtype.val hx).symm
  · subst hx
    refine ⟨TauCeti.GL2Borel.upperRightHom_mem K x, ?_⟩
    have hu : (⟨Matrix.GeneralLinearGroup.upperRightHom x,
        TauCeti.GL2Borel.upperRightHom_mem K x⟩ : TauCeti.GL2Borel K) =
        TauCeti.GL2Borel.unipotentHom x :=
      Subtype.ext (TauCeti.GL2Borel.coe_unipotentHom x).symm
    rw [hu, TauCeti.GL2Borel.diag_unipotentHom]

/-- The unipotent kernel `unipotentRad (oppBorel K) oppBorelDiag` coincides with the lower
unipotent radical `Matrix.GeneralLinearGroup.oppUnipotentSubgroup K`. -/
theorem unipotentRad_oppBorel_eq :
    unipotentRad (Matrix.GeneralLinearGroup.oppBorel K) Matrix.GeneralLinearGroup.oppBorelDiag =
      Matrix.GeneralLinearGroup.oppUnipotentSubgroup K := by
  ext g
  rw [mem_unipotentRad_iff, Matrix.GeneralLinearGroup.mem_oppUnipotentSubgroup_iff]
  refine ⟨fun ⟨hg, hker⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ :=
      (Matrix.GeneralLinearGroup.mem_ker_oppBorelDiag_iff (b := ⟨g, hg⟩)).mp
        (MonoidHom.mem_ker.mpr hker)
    refine ⟨c, ?_⟩
    simpa [Matrix.GeneralLinearGroup.coe_oppUnipotentHom] using (congrArg Subtype.val hc).symm
  · subst hc
    exact ⟨Matrix.GeneralLinearGroup.oppBorelMk_mem 1 1 c,
      Matrix.GeneralLinearGroup.oppBorelDiag_mk 1 1 c⟩

/-- Parabolic Frobenius reciprocity for upper Borel coinduction $I^{\mathrm{alg}}_B(\chi)$ on
$\mathrm{GL}_2(K)$: $\mathrm{Hom}_{E[\mathrm{GL}_2(K)]}(\rho, I^{\mathrm{alg}}_B(\chi)) \simeq_E
\mathrm{Hom}_{E[T(K)]}(r_B(\rho), \chi)$. -/
noncomputable def gl2BorelAlgIndFrobeniusEquiv
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ) :
    ρ.IntertwiningMap (gl2BorelAlgInd K χ) ≃ₗ[E]
      (jacquet (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
        TauCeti.GL2Borel.diag_surjective 1 ρ).IntertwiningMap (ofLinearCharacter χ) :=
  parabolicCoindFrobeniusEquiv (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
    TauCeti.GL2Borel.diag_surjective ρ (ofLinearCharacter χ)

theorem gl2BorelAlgIndFrobeniusEquiv_def
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ) :
    gl2BorelAlgIndFrobeniusEquiv ρ χ =
      parabolicCoindFrobeniusEquiv (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
        TauCeti.GL2Borel.diag_surjective ρ (ofLinearCharacter χ) := by
  rfl

@[simp, grind =]
theorem gl2BorelAlgIndFrobeniusEquiv_apply_mk
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ)
    (Φ : ρ.IntertwiningMap (gl2BorelAlgInd K χ)) (v : V) :
    gl2BorelAlgIndFrobeniusEquiv ρ χ Φ
        (Coinvariants.mk
          (ρ.comp (unipotentRad (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag).subtype) v) =
      (Φ v : GL (Fin 2) K → E) 1 := by
  rfl

@[simp, grind =]
theorem coe_gl2BorelAlgIndFrobeniusEquiv_symm_apply
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ)
    (φ : (jacquet (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      TauCeti.GL2Borel.diag_surjective 1 ρ).IntertwiningMap (ofLinearCharacter χ))
    (v : V) (g : GL (Fin 2) K) :
    ((gl2BorelAlgIndFrobeniusEquiv ρ χ).symm φ v : GL (Fin 2) K → E) g =
      φ (Coinvariants.mk
          (ρ.comp (unipotentRad (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag).subtype) (ρ g v)) := by
  rfl

/-- Parabolic Frobenius reciprocity for opposite Borel coinduction
$I^{\mathrm{alg}}_{\overline{B}}(\chi)$ on $\mathrm{GL}_2(K)$:
$\mathrm{Hom}_{E[\mathrm{GL}_2(K)]}(\rho, I^{\mathrm{alg}}_{\overline{B}}(\chi)) \simeq_E
\mathrm{Hom}_{E[T(K)]}(r_{\overline{B}}(\rho), \chi)$. -/
noncomputable def oppBorelAlgIndFrobeniusEquiv
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ) :
    ρ.IntertwiningMap (oppBorelAlgInd K χ) ≃ₗ[E]
      (jacquet (Matrix.GeneralLinearGroup.oppBorel K) Matrix.GeneralLinearGroup.oppBorelDiag
        Matrix.GeneralLinearGroup.oppBorelDiag_surjective 1 ρ).IntertwiningMap
        (ofLinearCharacter χ) :=
  parabolicCoindFrobeniusEquiv (Matrix.GeneralLinearGroup.oppBorel K)
    Matrix.GeneralLinearGroup.oppBorelDiag Matrix.GeneralLinearGroup.oppBorelDiag_surjective
    ρ (ofLinearCharacter χ)

theorem oppBorelAlgIndFrobeniusEquiv_def
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ) :
    oppBorelAlgIndFrobeniusEquiv ρ χ =
      parabolicCoindFrobeniusEquiv (Matrix.GeneralLinearGroup.oppBorel K)
        Matrix.GeneralLinearGroup.oppBorelDiag Matrix.GeneralLinearGroup.oppBorelDiag_surjective
        ρ (ofLinearCharacter χ) := by
  rfl

@[simp, grind =]
theorem oppBorelAlgIndFrobeniusEquiv_apply_mk
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ)
    (Φ : ρ.IntertwiningMap (oppBorelAlgInd K χ)) (v : V) :
    oppBorelAlgIndFrobeniusEquiv ρ χ Φ
        (Coinvariants.mk
          (ρ.comp (unipotentRad (Matrix.GeneralLinearGroup.oppBorel K)
            Matrix.GeneralLinearGroup.oppBorelDiag).subtype) v) =
      (Φ v : GL (Fin 2) K → E) 1 := by
  rfl

@[simp, grind =]
theorem coe_oppBorelAlgIndFrobeniusEquiv_symm_apply
    (ρ : Representation E (GL (Fin 2) K) V) (χ : Kˣ × Kˣ →* Eˣ)
    (φ : (jacquet (Matrix.GeneralLinearGroup.oppBorel K) Matrix.GeneralLinearGroup.oppBorelDiag
      Matrix.GeneralLinearGroup.oppBorelDiag_surjective 1 ρ).IntertwiningMap
      (ofLinearCharacter χ))
    (v : V) (g : GL (Fin 2) K) :
    ((oppBorelAlgIndFrobeniusEquiv ρ χ).symm φ v : GL (Fin 2) K → E) g =
      φ (Coinvariants.mk
          (ρ.comp (unipotentRad (Matrix.GeneralLinearGroup.oppBorel K)
            Matrix.GeneralLinearGroup.oppBorelDiag).subtype) (ρ g v)) := by
  rfl

end GL2ParabolicFrobenius

/-! ### Weyl involution intertwining between opposite and upper Borel coinductions -/

section WeylIntertwining

variable {ι E : Type*} [CommRing E] (K : Type*) [CommRing K]

private theorem weylLeftMul_mem_gl2BorelAlgIndSubmodule {χ : Kˣ × Kˣ →* Eˣ}
    {f : GL (Fin 2) K → E}
    (hf : f ∈ algParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
      Matrix.GeneralLinearGroup.oppBorelDiag χ) :
    (fun g ↦ f (TauCeti.GL2WeylElement K * g)) ∈
      algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
        (χ.comp ↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ)) := by
  rw [mem_algParabolicIndSubmodule_iff] at hf ⊢
  intro b g
  let b' := Matrix.GeneralLinearGroup.oppBorelWeylEquiv.symm b
  have hb' : TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) * g =
      (b' : GL (Fin 2) K) * (TauCeti.GL2WeylElement K * g) := by
    rw [Matrix.GeneralLinearGroup.oppBorelWeylEquiv_symm_apply]
    calc TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) * g
        = TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) *
            (TauCeti.GL2WeylElement K * TauCeti.GL2WeylElement K) * g := by
          rw [TauCeti.gl2WeylElement_mul_self, mul_one]
      _ = (TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) * TauCeti.GL2WeylElement K) *
            (TauCeti.GL2WeylElement K * g) := by group
  have hdiag : Matrix.GeneralLinearGroup.oppBorelDiag b' = (TauCeti.GL2Borel.diag b).swap := by
    have h1 := Matrix.GeneralLinearGroup.gl2Borel_diag_oppBorelWeylEquiv b'
    rw [MulEquiv.apply_symm_apply] at h1
    exact Prod.swap_injective (h1.symm.trans (Prod.swap_swap _).symm)
  rw [← mul_assoc, hb', hf b' (TauCeti.GL2WeylElement K * g), hdiag]
  rfl

private theorem weylLeftMul_mem_oppBorelAlgIndSubmodule {χ : Kˣ × Kˣ →* Eˣ}
    {f : GL (Fin 2) K → E}
    (hf : f ∈ algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (χ.comp ↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ))) :
    (fun g ↦ f (TauCeti.GL2WeylElement K * g)) ∈
      algParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
        Matrix.GeneralLinearGroup.oppBorelDiag χ := by
  rw [mem_algParabolicIndSubmodule_iff] at hf ⊢
  intro b g
  let b' := Matrix.GeneralLinearGroup.oppBorelWeylEquiv b
  have hb' : TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) * g =
      (b' : GL (Fin 2) K) * (TauCeti.GL2WeylElement K * g) := by
    rw [Matrix.GeneralLinearGroup.oppBorelWeylEquiv_apply]
    calc TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) * g
        = TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) *
            (TauCeti.GL2WeylElement K * TauCeti.GL2WeylElement K) * g := by
          rw [TauCeti.gl2WeylElement_mul_self, mul_one]
      _ = (TauCeti.GL2WeylElement K * (b : GL (Fin 2) K) * TauCeti.GL2WeylElement K) *
            (TauCeti.GL2WeylElement K * g) := by group
  rw [← mul_assoc, hb', hf b' (TauCeti.GL2WeylElement K * g)]
  have hswap : (↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ) : Kˣ × Kˣ →* Kˣ × Kˣ)
      (TauCeti.GL2Borel.diag b') = Matrix.GeneralLinearGroup.oppBorelDiag b := by
    change (TauCeti.GL2Borel.diag (Matrix.GeneralLinearGroup.oppBorelWeylEquiv b)).swap = _
    rw [Matrix.GeneralLinearGroup.gl2Borel_diag_oppBorelWeylEquiv, Prod.swap_swap]
  rw [MonoidHom.comp_apply, hswap]

/-- Canonical $\mathrm{GL}_2(K)$-representation isomorphism
$I^{\mathrm{alg}}_{\overline{B}}(\chi) \xrightarrow{\sim} I^{\mathrm{alg}}_B(\chi \circ
\mathrm{swap})$ given by left multiplication $(W_0 f)(g) = f(w_0 g)$. -/
def oppBorelAlgIndWeylEquiv (χ : Kˣ × Kˣ →* Eˣ) :
    (oppBorelAlgInd K χ).Equiv
      (gl2BorelAlgInd K (χ.comp ↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ))) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun f := ⟨fun g ↦ (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g),
        weylLeftMul_mem_gl2BorelAlgIndSubmodule K f.2⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
    { toFun f := ⟨fun g ↦ (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g),
        weylLeftMul_mem_oppBorelAlgIndSubmodule K f.2⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
    (LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
      change (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * (TauCeti.GL2WeylElement K * g)) =
        (f : GL (Fin 2) K → E) g
      rw [← mul_assoc, TauCeti.gl2WeylElement_mul_self, one_mul]))
    (LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
      change (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * (TauCeti.GL2WeylElement K * g)) =
        (f : GL (Fin 2) K → E) g
      rw [← mul_assoc, TauCeti.gl2WeylElement_mul_self, one_mul]))
  isIntertwining' h := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_gl2BorelAlgInd_apply]
    change (oppBorelAlgInd K χ h f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g) =
      (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * (g * h))
    rw [coe_oppBorelAlgInd_apply, mul_assoc])

@[simp, grind =]
theorem coe_oppBorelAlgIndWeylEquiv_apply (χ : Kˣ × Kˣ →* Eˣ)
    (f : algParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
      Matrix.GeneralLinearGroup.oppBorelDiag χ) (g : GL (Fin 2) K) :
    (oppBorelAlgIndWeylEquiv K χ f : GL (Fin 2) K → E) g =
      (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g) := by
  rfl

@[simp, grind =]
theorem coe_oppBorelAlgIndWeylEquiv_symm_apply (χ : Kˣ × Kˣ →* Eˣ)
    (f : algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (χ.comp ↑(MulEquiv.prodComm : Kˣ × Kˣ ≃* Kˣ × Kˣ))) (g : GL (Fin 2) K) :
    ((oppBorelAlgIndWeylEquiv K χ).symm f : GL (Fin 2) K → E) g =
      (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g) := by
  rfl

variable {K}

/-- Specialization of `oppBorelAlgIndWeylEquiv` to twisted algebraic torus characters:
$I^{\mathrm{alg}}_{\overline{B}}(\chi^{\overline{B}}_{\alpha, h_S}) \xrightarrow{\sim}
I^{\mathrm{alg}}_B(\chi^B_{\alpha, h_S})$ via $(W_0 f)(g) = f(w_0 g)$. -/
def oppBorelAlgIndTwistedWeylEquiv (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    (oppBorelAlgInd K (twistedLowerAlgTorusChar emb S α h)).Equiv
      (gl2BorelAlgInd K (twistedUpperAlgTorusChar emb S α h)) :=
  (oppBorelAlgIndWeylEquiv K (twistedLowerAlgTorusChar emb S α h)).trans
    (Equiv.mk
      (LinearEquiv.ofEq _ _
        (congrArg (algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag)
          (twistedLowerAlgTorusChar_comp_swap emb S α h)))
      fun h' ↦ LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_gl2BorelAlgInd_apply]
        change (gl2BorelAlgInd K _ h' f : GL (Fin 2) K → E) g = (f : GL (Fin 2) K → E) (g * h')
        exact coe_gl2BorelAlgInd_apply K _ h' f g))

@[simp, grind =]
theorem coe_oppBorelAlgIndTwistedWeylEquiv_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ))
    (f : algParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
      Matrix.GeneralLinearGroup.oppBorelDiag (twistedLowerAlgTorusChar emb S α h))
    (g : GL (Fin 2) K) :
    (oppBorelAlgIndTwistedWeylEquiv emb S α h f : GL (Fin 2) K → E) g =
      (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g) := by
  rfl

@[simp, grind =]
theorem coe_oppBorelAlgIndTwistedWeylEquiv_symm_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ))
    (f : algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (twistedUpperAlgTorusChar emb S α h))
    (g : GL (Fin 2) K) :
    ((oppBorelAlgIndTwistedWeylEquiv emb S α h).symm f : GL (Fin 2) K → E) g =
      (f : GL (Fin 2) K → E) (TauCeti.GL2WeylElement K * g) := by
  rfl

end WeylIntertwining

end Representation
