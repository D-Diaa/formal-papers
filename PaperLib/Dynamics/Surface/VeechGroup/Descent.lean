module

public import PaperLib.Dynamics.Surface.Subdivision
public import PaperLib.Dynamics.Surface.VeechGroup.Basic

/-!
# Subdivided Torus Affine Groups, Covering Descent, and Proper Veech Witnesses

Building on `PaperLib.Dynamics.Surface.Subdivision` and
`PaperLib.Dynamics.Surface.VeechGroup.Basic`, this module classifies the combinatorial affine
group $\mathrm{Aff}(T_m)$ on subdivided tori via affine maps on $(\mathbb{Z}/m\mathbb{Z})^2$,
establishes universal torus descent and intermediate normal-covering descent along origami
coverings, and exhibits the horizontal domino origami whose Veech group is a proper subgroup of
$\mathrm{SL}_2(\mathbb{Z})$ together with non-vacuity and non-tautology witnesses.

## Main declarations

- `Dynamics.Origami.torusVertexCornerEquiv`, `Dynamics.Origami.torusAffTranslation`,
  `Dynamics.Origami.torusVertexCornerEquiv_affVertexHom_symm`,
  `Dynamics.Origami.existsUnique_torusAff`, `Dynamics.Origami.veechSubgroup_torus`: corner
  bijection $V(T_m) \simeq (\mathbb{Z}/m\mathbb{Z})^2$, affine classification of
  $\mathrm{Aff}(T_m)$, and $\mathrm{SL}(T_m) = \mathrm{SL}_2(\mathbb{Z})$.
- `Dynamics.Origami.AffDescendsAlong`, `Dynamics.Origami.deckSubgroup`,
  `Dynamics.Origami.IsNormalCovering`, `Dynamics.Origami.AffDescendsAlong.affDerivative_eq`,
  `Dynamics.Origami.AffDescendsAlong.vertexMap_comp_affVertexHom`,
  `Dynamics.Origami.AffDescendsAlong.vertexBranchingIndex_affVertexHom`,
  `Dynamics.Origami.existsUnique_affDescendsAlong_torus`,
  `Dynamics.Origami.exists_affDescendsAlong_intermediate_of_isNormalCovering`: covering descent,
  normal origami coverings, unique descent to $T_m$, and intermediate normal-covering descent.
- `Dynamics.Origami.domino`, `Dynamics.Origami.modularS_notMem_veechSubgroup_domino`,
  `Dynamics.Origami.veechSubgroup_domino_ne_top`: horizontal domino proper Veech subgroup witness.
-/

@[expose] public section

namespace Dynamics

namespace Origami

/-! ### 1. Subdivided Torus Affine Group $\mathrm{Aff}(T_m)$ -/

section TorusAffineGroup

private def torusSqVec (m : ℕ) : ZMod m × ZMod m ≃ (Fin 2 → ZMod m) where
  toFun p := ![p.2, p.1]
  invFun v := (v 1, v 0)
  left_inv := fun ⟨r, c⟩ ↦ rfl
  right_inv v := by ext k; fin_cases k <;> rfl

private def torusExpVec (m : ℕ) (w : FreeGroup (Fin 2)) : Fin 2 → ZMod m :=
  fun k ↦ (FreeGroup.expVecTwo w k : ZMod m)

private lemma torusSqVec_freeMonodromyHom (m : ℕ) (w : FreeGroup (Fin 2)) (p : ZMod m × ZMod m) :
    torusSqVec m ((torus m).freeMonodromyHom w p) = torusSqVec m p + torusExpVec m w := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => ext k; simp [torusExpVec]
  | of i =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases p with ⟨r, c⟩ <;> (ext k; fin_cases k <;> simp [torusSqVec, torusExpVec])
  | inv_of i _ =>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases p with ⟨r, c⟩ <;>
      (ext k; fin_cases k <;> simp [torusSqVec, torusExpVec, sub_eq_add_neg])
  | mul u v ihu ihv =>
    rw [map_mul, Equiv.Perm.mul_apply, ihu, ihv]
    ext k; simp [torusExpVec]; ring

private lemma sl2Cast_eq_ringHom (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.map (Int.cast : ℤ → ZMod m) = M.map (Int.castRingHom (ZMod m)) := rfl

private lemma sl2Cast_mulVec_mul (m : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ZMod m) :
    (M.map (Int.cast : ℤ → ZMod m)).mulVec ((N.map (Int.cast : ℤ → ZMod m)).mulVec v) =
      ((M * N).map (Int.cast : ℤ → ZMod m)).mulVec v := by
  rw [sl2Cast_eq_ringHom m M, sl2Cast_eq_ringHom m N, sl2Cast_eq_ringHom m (M * N),
    Matrix.mulVec_mulVec, Matrix.map_mul]

private lemma sl2Cast_mulVec_inv_left (m : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (v : Fin 2 → ZMod m) :
    ((A⁻¹).1.map (Int.cast : ℤ → ZMod m)).mulVec ((A.1.map (Int.cast : ℤ → ZMod m)).mulVec v) =
      v := by
  rw [sl2Cast_mulVec_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, sl2Cast_eq_ringHom,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private lemma sl2Cast_mulVec_inv_right (m : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (v : Fin 2 → ZMod m) :
    (A.1.map (Int.cast : ℤ → ZMod m)).mulVec (((A⁻¹).1.map (Int.cast : ℤ → ZMod m)).mulVec v) =
      v := by
  rw [sl2Cast_mulVec_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, sl2Cast_eq_ringHom,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private lemma torusExpVec_aut_apply (m : ℕ) (φ : FreeGroup.specialAutTwo)
    (w : FreeGroup (Fin 2)) :
    torusExpVec m (φ.1 w) =
      ((FreeGroup.specialAutTwoToSL φ).1.map (Int.cast : ℤ → ZMod m)).mulVec (torusExpVec m w) := by
  ext k
  simp only [torusExpVec, FreeGroup.coe_specialAutTwoToSL,
    congrFun (FreeGroup.expVecTwo_aut_apply φ.1 w) k,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  push_cast; rfl

private lemma exists_intCast_zmod (m : ℕ) (x : ZMod m) : ∃ z : ℤ, (z : ZMod m) = x := by
  cases m with
  | zero => exact ⟨x, rfl⟩
  | succ n => exact ⟨x.val, by simp⟩

private lemma isConnected_torus_all (m : ℕ) : (torus m).IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨(0, 0)⟩, ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩⟩
  obtain ⟨zi, hzi⟩ := exists_intCast_zmod m (i₂ - i₁)
  obtain ⟨zj, hzj⟩ := exists_intCast_zmod m (j₂ - j₁)
  let w : FreeGroup (Fin 2) := (FreeGroup.of 1) ^ zi * (FreeGroup.of 0) ^ zj
  refine ⟨⟨(torus m).freeMonodromyHom w, (torus m).freeMonodromyHom_mem_monodromySubgroup w⟩,
    (torusSqVec m).injective ?_⟩
  change torusSqVec m ((torus m).freeMonodromyHom w (i₁, j₁)) = torusSqVec m (i₂, j₂)
  rw [torusSqVec_freeMonodromyHom]
  ext k; fin_cases k <;> simp [w, torusSqVec, torusExpVec, hzj, hzi]

private lemma torusSqVec_affineLift_apply (m : ℕ) (g : (torus m).AffineLiftSubgroup)
    (p : ZMod m × ZMod m) :
    torusSqVec m (g.1.2 p) =
      ((FreeGroup.specialAutTwoToSL g.1.1).1.map (Int.cast : ℤ → ZMod m)).mulVec (torusSqVec m p) +
        torusSqVec m (g.1.2 (0, 0)) := by
  obtain ⟨zi, hzi⟩ := exists_intCast_zmod m p.1
  obtain ⟨zj, hzj⟩ := exists_intCast_zmod m p.2
  let w : FreeGroup (Fin 2) := (FreeGroup.of 1) ^ zi * (FreeGroup.of 0) ^ zj
  have hexp : torusExpVec m w = torusSqVec m p := by
    ext k; fin_cases k <;> simp [w, torusSqVec, torusExpVec, hzj, hzi]
  have hwp : (torus m).freeMonodromyHom w (0, 0) = p := (torusSqVec m).injective <| by
    rw [torusSqVec_freeMonodromyHom, hexp]; ext k; fin_cases k <;> simp [torusSqVec]
  rw [← hwp, g.2.map_freeMonodromyHom, hwp, torusSqVec_freeMonodromyHom,
    torusExpVec_aut_apply, hexp, add_comm]

private def torusAffineLiftPerm (m : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (c : Fin 2 → ZMod m) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (torusSqVec m).symm ((A.1.map (Int.cast : ℤ → ZMod m)).mulVec (torusSqVec m p) + c)
  invFun p :=
    (torusSqVec m).symm (((A⁻¹).1.map (Int.cast : ℤ → ZMod m)).mulVec (torusSqVec m p - c))
  left_inv p := (torusSqVec m).injective <| by
    simp only [Equiv.apply_symm_apply, add_sub_cancel_right]
    exact sl2Cast_mulVec_inv_left m A (torusSqVec m p)
  right_inv p := (torusSqVec m).injective <| by
    simp only [Equiv.apply_symm_apply]
    rw [sl2Cast_mulVec_inv_right m A, sub_add_cancel]

private lemma isAffineIntertwining_torusAffineLiftPerm (m : ℕ) (φ : FreeGroup.specialAutTwo)
    (c : Fin 2 → ZMod m) :
    (torus m).IsAffineIntertwining φ.1
      (torusAffineLiftPerm m (FreeGroup.specialAutTwoToSL φ) c) := fun w p ↦
  (torusSqVec m).injective <| by
    dsimp only [torusAffineLiftPerm, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply, torusSqVec_freeMonodromyHom, torusSqVec_freeMonodromyHom,
      Equiv.apply_symm_apply, Matrix.mulVec_add, torusExpVec_aut_apply]
    abel

private def torusTranslationPerm (m : ℕ) (d : Fin 2 → ZMod m) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.1 + d 1, p.2 + d 0)
  invFun p := (p.1 - d 1, p.2 - d 0)
  left_inv := fun ⟨r, c⟩ ↦ by ext <;> simp
  right_inv := fun ⟨r, c⟩ ↦ by ext <;> simp

private lemma isTranslationAut_torusTranslationPerm (m : ℕ) (d : Fin 2 → ZMod m) :
    (torus m).IsTranslationAut (torusTranslationPerm m d) := by
  rw [isTranslationAut_iff]
  exact ⟨fun ⟨r, c⟩ ↦ by ext <;> simp [torusTranslationPerm]; ring,
    fun ⟨r, c⟩ ↦ by ext <;> simp [torusTranslationPerm]; ring⟩

/-- Corner bijection $\nu_m : V(T_m) \xrightarrow{\sim} (\mathbb{Z}/m\mathbb{Z})^2$ sending the
vertex class $[(i, j)]_{T_m}$ of row `i` and column `j` to `![j + 1, i + 1]`. -/
def torusVertexCornerEquiv (m : ℕ) : (torus m).Vertices ≃ (Fin 2 → ZMod m) where
  toFun v := ![((torusVerticesEquivProd m v).2 + 1), ((torusVerticesEquivProd m v).1 + 1)]
  invFun u := (torus m).vertexMk (u 1 - 1, u 0 - 1)
  left_inv v := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (torus m).vertexMk_surjective v
    simp
  right_inv u := by
    ext k; fin_cases k <;> simp

/-- Definitional unfolding of `torusVertexCornerEquiv`. -/
lemma torusVertexCornerEquiv_def (m : ℕ) (v : (torus m).Vertices) :
    torusVertexCornerEquiv m v =
      ![((torusVerticesEquivProd m v).2 + 1), ((torusVerticesEquivProd m v).1 + 1)] := rfl

/-- Evaluation of `torusVertexCornerEquiv m` on a vertex class `[(i, j)]`. -/
@[simp, grind =] lemma torusVertexCornerEquiv_vertexMk (m : ℕ) (i j : ZMod m) :
    torusVertexCornerEquiv m ((torus m).vertexMk (i, j)) = ![j + 1, i + 1] := rfl

/-- Evaluation of the inverse `(torusVertexCornerEquiv m).symm` at `v : Fin 2 → ZMod m`. -/
@[simp, grind =] lemma torusVertexCornerEquiv_symm_apply (m : ℕ) (v : Fin 2 → ZMod m) :
    (torusVertexCornerEquiv m).symm v = (torus m).vertexMk (v 1 - 1, v 0 - 1) := rfl

/-- The upper-right corner vertex class `[(-1, -1)]` maps to `0` under
`torusVertexCornerEquiv m`. -/
@[grind =] lemma torusVertexCornerEquiv_vertexMk_corner (m : ℕ) :
    torusVertexCornerEquiv m ((torus m).vertexMk (-1, -1)) = 0 := by
  ext k; fin_cases k <;> simp

/-- Translation vector $b_f = \nu_m(\Psi_{T_m}(f)(\nu_m^{-1}(0))) \in (\mathbb{Z}/m\mathbb{Z})^2$
of $f \in \mathrm{Aff}(T_m)$. -/
noncomputable def torusAffTranslation (m : ℕ) (f : (torus m).Aff) : Fin 2 → ZMod m :=
  torusVertexCornerEquiv m ((torus m).affVertexHom f ((torusVertexCornerEquiv m).symm 0))

/-- Definitional unfolding of `torusAffTranslation`. -/
lemma torusAffTranslation_def (m : ℕ) (f : (torus m).Aff) :
    torusAffTranslation m f =
      torusVertexCornerEquiv m
        ((torus m).affVertexHom f ((torusVertexCornerEquiv m).symm 0)) := rfl

/-- Under `torusVertexCornerEquiv m`, every $f \in \mathrm{Aff}(T_m)$ acts on
`Fin 2 → ZMod m` as $v \mapsto \overline{D_{T_m}(f)} v + b_f$. -/
@[grind =] theorem torusVertexCornerEquiv_affVertexHom_symm (m : ℕ) (f : (torus m).Aff)
    (v : Fin 2 → ZMod m) :
    torusVertexCornerEquiv m ((torus m).affVertexHom f ((torusVertexCornerEquiv m).symm v)) =
      (((torus m).affDerivative f).1.map (Int.cast : ℤ → ZMod m)).mulVec v +
        torusAffTranslation m f := by
  have hex : ∃ b : Fin 2 → ZMod m, ∀ w : Fin 2 → ZMod m,
      torusVertexCornerEquiv m ((torus m).affVertexHom f ((torusVertexCornerEquiv m).symm w)) =
        (((torus m).affDerivative f).1.map (Int.cast : ℤ → ZMod m)).mulVec w + b := by
    induction f using aff_induction_on with | hm g =>
    let ones : Fin 2 → ZMod m := ![1, 1]
    have hcoord : ∀ p : ZMod m × ZMod m,
        torusVertexCornerEquiv m ((torus m).vertexMk p) = torusSqVec m p + ones :=
      fun ⟨r, c⟩ ↦ by ext k; fin_cases k <;> rfl
    let M : Matrix (Fin 2) (Fin 2) (ZMod m) :=
      (FreeGroup.specialAutTwoToSL g.1.1).1.map (Int.cast : ℤ → ZMod m)
    refine ⟨-(M.mulVec ones) + torusSqVec m (g.1.2 (0, 0)) +
      torusExpVec m (specialAutConjElem g.1.1)⁻¹ + ones, fun w ↦ ?_⟩
    let p : ZMod m × ZMod m := (w 1 - 1, w 0 - 1)
    have hp_sq : torusSqVec m p = w - ones := by
      ext k; fin_cases k <;> simp [p, torusSqVec, ones, sub_eq_add_neg]
    rw [torusVertexCornerEquiv_symm_apply,
      (torus m).affVertexHom_affMk_vertexMk g (specialAutConjElem_spec g.1.1) p,
      hcoord, torusSqVec_freeMonodromyHom, torusSqVec_affineLift_apply, hp_sq,
      affDerivative_affMk]
    change M.mulVec (w - ones) + torusSqVec m (g.1.2 (0, 0)) +
      torusExpVec m (specialAutConjElem g.1.1)⁻¹ + ones =
      M.mulVec w + (-(M.mulVec ones) + torusSqVec m (g.1.2 (0, 0)) +
        torusExpVec m (specialAutConjElem g.1.1)⁻¹ + ones)
    rw [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]
    abel
  obtain ⟨b, hb⟩ := hex
  have hb0 : torusAffTranslation m f = b := by
    rw [torusAffTranslation_def, hb 0, Matrix.mulVec_zero, zero_add]
  rw [hb0, hb v]

/-- The identity element of `(torus m).Aff` has zero translation vector. -/
@[simp, grind =] lemma torusAffTranslation_one (m : ℕ) : torusAffTranslation m 1 = 0 := by
  rw [torusAffTranslation_def, map_one, Equiv.Perm.one_apply, Equiv.apply_symm_apply]

/-- Semidirect-product $1$-cocycle law for `torusAffTranslation` under multiplication in
`(torus m).Aff`. -/
@[simp, grind =] lemma torusAffTranslation_mul (m : ℕ) (f g : (torus m).Aff) :
    torusAffTranslation m (f * g) =
      (((torus m).affDerivative f).1.map (Int.cast : ℤ → ZMod m)).mulVec
        (torusAffTranslation m g) + torusAffTranslation m f := by
  rw [torusAffTranslation_def, map_mul, Equiv.Perm.mul_apply,
    ← (torusVertexCornerEquiv m).symm_apply_apply
      ((torus m).affVertexHom g ((torusVertexCornerEquiv m).symm 0)),
    torusVertexCornerEquiv_affVertexHom_symm, ← torusAffTranslation_def]

/-- **Classification of the Subdivided Torus Affine Group $\mathrm{Aff}(T_m)$**: for every
$m \in \mathbb{N}$, $A \in \mathrm{SL}_2(\mathbb{Z})$, and $b \in (\mathbb{Z}/m\mathbb{Z})^2$,
there exists a unique $f \in \mathrm{Aff}(T_m)$ with derivative $A$ and corner vertex action
$v \mapsto \overline{A} v + b$. -/
theorem existsUnique_torusAff (m : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (b : Fin 2 → ZMod m) :
    ∃! f : (torus m).Aff, (torus m).affDerivative f = A ∧ ∀ v : Fin 2 → ZMod m,
      torusVertexCornerEquiv m ((torus m).affVertexHom f ((torusVertexCornerEquiv m).symm v)) =
        (A.1.map (Int.cast : ℤ → ZMod m)).mulVec v + b := by
  obtain ⟨φ, hφ⟩ := FreeGroup.specialAutTwoToSL_surjective A
  let f₀ : (torus m).Aff :=
    (torus m).affMk ⟨(φ, torusAffineLiftPerm m (FreeGroup.specialAutTwoToSL φ) 0),
      ((torus m).mem_affineLiftSubgroup_iff _).mpr (isAffineIntertwining_torusAffineLiftPerm m φ 0)⟩
  let d : Fin 2 → ZMod m := b - torusAffTranslation m f₀
  let δ : (torus m).autSubgroup := ⟨torusTranslationPerm m d,
    ((torus m).mem_autSubgroup_iff _).mpr (isTranslationAut_torusTranslationPerm m d)⟩
  have hδ_act : ∀ w : Fin 2 → ZMod m,
      torusVertexCornerEquiv m ((torus m).affVertexHom ((torus m).autToAff δ)
        ((torusVertexCornerEquiv m).symm w)) = w + d := fun w ↦ by
    rw [torusVertexCornerEquiv_symm_apply, affVertexHom_autToAff_vertexMk]
    ext k; fin_cases k <;> (simp [δ, torusTranslationPerm]; ring)
  let f : (torus m).Aff := (torus m).autToAff δ * f₀
  have hf_der : (torus m).affDerivative f = A := by
    rw [map_mul, affDerivative_autToAff, one_mul]; exact hφ
  have hf_act : ∀ v : Fin 2 → ZMod m,
      torusVertexCornerEquiv m ((torus m).affVertexHom f ((torusVertexCornerEquiv m).symm v)) =
        (A.1.map (Int.cast : ℤ → ZMod m)).mulVec v + b := fun v ↦ by
    rw [map_mul, Equiv.Perm.mul_apply,
      ← (torusVertexCornerEquiv m).symm_apply_apply
        ((torus m).affVertexHom f₀ ((torusVertexCornerEquiv m).symm v)),
      hδ_act, torusVertexCornerEquiv_affVertexHom_symm,
      show (torus m).affDerivative f₀ = A from hφ]
    simp [d, add_assoc]
  refine ⟨f, ⟨hf_der, hf_act⟩, fun f' ⟨hf'_der, hf'_act⟩ ↦ ?_⟩
  have hker : f⁻¹ * f' ∈ (torus m).affDerivative.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hf_der, hf'_der, inv_mul_cancel]
  rw [ker_affDerivative_eq_range_autToAff] at hker
  obtain ⟨τ, hτ⟩ := hker
  have hvert_eq : (torus m).affVertexHom f' = (torus m).affVertexHom f := by
    ext u; apply (torusVertexCornerEquiv m).injective
    obtain ⟨v, rfl⟩ := (torusVertexCornerEquiv m).symm.surjective u
    exact (hf'_act v).trans (hf_act v).symm
  have hτ_one : τ = 1 := by
    apply Subtype.ext; apply Equiv.ext; intro s
    have hv : (torus m).affVertexHom ((torus m).autToAff τ)
        ((torus m).vertexMk s) = (torus m).vertexMk s := by
      rw [hτ, map_mul, map_inv, hvert_eq, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [affVertexHom_autToAff_vertexMk] at hv
    exact vertexMk_torus_injective m hv
  rw [hτ_one, map_one] at hτ
  exact (inv_mul_eq_one.mp hτ.symm).symm

/-- For every $m \in \mathbb{N}$, the Veech group of `Origami.torus m` is all of
$\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp, grind =] theorem veechSubgroup_torus (m : ℕ) : (torus m).veechSubgroup = ⊤ := by
  rw [eq_top_iff]; intro A hA
  obtain ⟨f, ⟨hf, hact⟩, huniq⟩ := existsUnique_torusAff m A 0
  exact ⟨f, hf⟩

end TorusAffineGroup

/-! ### 2. Covering Descent and Intermediate Normal-Covering Descent -/

section CoveringDescent

variable {Sq₁ Sq₂ Sq₃ : Type*}

/-- An affine automorphism $f_1 \in \mathrm{Aff}(O_1)$ descends along $p : \mathrm{Sq}_1 \to
\mathrm{Sq}_2$ to $f_2 \in \mathrm{Aff}(O_2)$ if they admit lifts sharing the same
$\varphi \in \mathrm{SAut}(F_2)$ intertwined by $p$. -/
def AffDescendsAlong (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂)
    (f₁ : O₁.Aff) (f₂ : O₂.Aff) : Prop :=
  ∃ (g₁ : O₁.AffineLiftSubgroup) (g₂ : O₂.AffineLiftSubgroup),
    O₁.affMk g₁ = f₁ ∧ O₂.affMk g₂ = f₂ ∧ g₁.1.1 = g₂.1.1 ∧
      ∀ s : Sq₁, p (g₁.1.2 s) = g₂.1.2 (p s)

/-- Definitional unfolding of `AffDescendsAlong`. -/
lemma affDescendsAlong_def (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂)
    (f₁ : O₁.Aff) (f₂ : O₂.Aff) :
    AffDescendsAlong O₁ O₂ p f₁ f₂ =
      (∃ (g₁ : O₁.AffineLiftSubgroup) (g₂ : O₂.AffineLiftSubgroup),
        O₁.affMk g₁ = f₁ ∧ O₂.affMk g₂ = f₂ ∧ g₁.1.1 = g₂.1.1 ∧
          ∀ s : Sq₁, p (g₁.1.2 s) = g₂.1.2 (p s)) := rfl

/-- Unfolding equivalence for `AffDescendsAlong`. -/
@[simp, grind =] lemma affDescendsAlong_iff (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂)
    (f₁ : O₁.Aff) (f₂ : O₂.Aff) :
    AffDescendsAlong O₁ O₂ p f₁ f₂ ↔
      ∃ (g₁ : O₁.AffineLiftSubgroup) (g₂ : O₂.AffineLiftSubgroup),
        O₁.affMk g₁ = f₁ ∧ O₂.affMk g₂ = f₂ ∧ g₁.1.1 = g₂.1.1 ∧
          ∀ s : Sq₁, p (g₁.1.2 s) = g₂.1.2 (p s) := Iff.rfl

/-- Given `AffDescendsAlong O₁ O₂ p f₁ f₂` along an origami covering `hp : IsCovering O₁ O₂ p`,
any prescribed lift `y₁` of `f₁` admits a matching lift `y₂` of `f₂` sharing `y₁.1.1`. -/
lemma AffDescendsAlong.exists_downstairs_of_affMk_eq {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂)
    (y₁ : O₁.AffineLiftSubgroup) (hy₁ : O₁.affMk y₁ = f₁) :
    ∃ y₂ : O₂.AffineLiftSubgroup,
      O₂.affMk y₂ = f₂ ∧ y₁.1.1 = y₂.1.1 ∧ ∀ s : Sq₁, p (y₁.1.2 s) = y₂.1.2 (p s) := by
  rcases hd with ⟨x₁, x₂, hx₁, hx₂, hφ, hsemi⟩
  obtain ⟨u, hu⟩ := (O₁.affMk_eq_iff x₁ y₁).mp (hx₁.trans hy₁.symm)
  have hy₁_eq : y₁ = x₁ * O₁.innerAffineHom u := by rw [hu, mul_inv_cancel_left]
  refine ⟨x₂ * O₂.innerAffineHom u, by simp [hx₂], ?_, fun s ↦ ?_⟩
  · change y₁.1.1 = x₂.1.1 * (O₂.innerAffineHom u).1.1
    rw [hy₁_eq]; exact congrArg (· * ⟨MulAut.conj u, FreeGroup.conj_mem_specialAutTwo u⟩) hφ
  · rw [hy₁_eq]
    change p (x₁.1.2 (O₁.freeMonodromyHom u s)) = x₂.1.2 (O₂.freeMonodromyHom u (p s))
    rw [hsemi, hp.map_freeMonodromyHom]

/-- Identity elements satisfy `AffDescendsAlong` along any map `p`. -/
theorem affDescendsAlong_one (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) :
    AffDescendsAlong O₁ O₂ p 1 1 :=
  ⟨1, 1, map_one _, map_one _, rfl, fun _ ↦ rfl⟩

/-- `AffDescendsAlong` is closed under multiplication. -/
theorem AffDescendsAlong.mul {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    {f₁ g₁ : O₁.Aff} {f₂ g₂ : O₂.Aff} (hf : AffDescendsAlong O₁ O₂ p f₁ f₂)
    (hg : AffDescendsAlong O₁ O₂ p g₁ g₂) : AffDescendsAlong O₁ O₂ p (f₁ * g₁) (f₂ * g₂) := by
  rcases hf with ⟨x₁, x₂, rfl, rfl, hφx, hx⟩
  rcases hg with ⟨y₁, y₂, rfl, rfl, hφy, hy⟩
  refine ⟨x₁ * y₁, x₂ * y₂, map_mul _ _ _, map_mul _ _ _, ?_, fun s ↦ ?_⟩
  · change x₁.1.1 * y₁.1.1 = x₂.1.1 * y₂.1.1; rw [hφx, hφy]
  · change p (x₁.1.2 (y₁.1.2 s)) = x₂.1.2 (y₂.1.2 (p s)); rw [hx, hy]

/-- `AffDescendsAlong` is closed under inversion. -/
theorem AffDescendsAlong.inv {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hf : AffDescendsAlong O₁ O₂ p f₁ f₂) :
    AffDescendsAlong O₁ O₂ p f₁⁻¹ f₂⁻¹ := by
  rcases hf with ⟨x₁, x₂, rfl, rfl, hφ, hx⟩
  exact ⟨x₁⁻¹, x₂⁻¹, map_inv _ _, map_inv _ _, congrArg Inv.inv hφ, fun s ↦
    x₂.1.2.injective (by simpa using (hx (x₁.1.2⁻¹ s)).symm)⟩

/-- `AffDescendsAlong` composes along a base origami covering $q : O_2 \to O_3$. -/
theorem AffDescendsAlong.comp {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {O₃ : Origami Sq₃}
    {q : Sq₂ → Sq₃} {p : Sq₁ → Sq₂} (hq : IsCovering O₂ O₃ q)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} {f₃ : O₃.Aff} (hdq : AffDescendsAlong O₂ O₃ q f₂ f₃)
    (hdp : AffDescendsAlong O₁ O₂ p f₁ f₂) : AffDescendsAlong O₁ O₃ (q ∘ p) f₁ f₃ := by
  rcases hdp with ⟨x₁, x₂, hx₁, hx₂, hφ₁₂, hp_semi⟩
  obtain ⟨x₃, hx₃, hφ₂₃, hq_semi⟩ := hdq.exists_downstairs_of_affMk_eq hq x₂ hx₂
  exact ⟨x₁, x₃, hx₁, hx₃, hφ₁₂.trans hφ₂₃, fun s ↦ by simp [hp_semi, hq_semi]⟩

/-- Along a surjective origami covering $p : O_1 \to O_2$, any descended affine automorphism
$f_2 \in \mathrm{Aff}(O_2)$ is uniquely determined by $f_1$. -/
theorem AffDescendsAlong.unique_of_surjective {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (hsurj : Function.Surjective p)
    {f₁ : O₁.Aff} {f₂ f₂' : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂)
    (hd' : AffDescendsAlong O₁ O₂ p f₁ f₂') : f₂ = f₂' := by
  obtain ⟨x₁, rfl⟩ := O₁.affMk_surjective f₁
  obtain ⟨x₂, rfl, hφ, hs⟩ := hd.exists_downstairs_of_affMk_eq hp x₁ rfl
  obtain ⟨x₂', rfl, hφ', hs'⟩ := hd'.exists_downstairs_of_affMk_eq hp x₁ rfl
  congr 1; apply Subtype.ext; refine Prod.ext (hφ.symm.trans hφ') (Equiv.ext fun t ↦ ?_)
  obtain ⟨s, rfl⟩ := hsurj t
  exact (hs s).symm.trans (hs' s)

/-- Covering descent preserves the $\mathrm{SL}_2(\mathbb{Z})$ affine derivative:
$D_{O_1}(f_1) = D_{O_2}(f_2)$. -/
theorem AffDescendsAlong.affDerivative_eq {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) :
    O₁.affDerivative f₁ = O₂.affDerivative f₂ := by
  rcases hd with ⟨x₁, x₂, rfl, rfl, hφ, hsemi⟩
  rw [affDerivative_affMk, affDerivative_affMk, hφ]

/-- Pointwise vertex equivariance $p_*(\Psi_{O_1}(f_1)(v)) = \Psi_{O_2}(f_2)(p_*(v))$ along an
origami covering $p : O_1 \to O_2$. -/
theorem AffDescendsAlong.vertexMap_affVertexHom {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) {f₁ : O₁.Aff} {f₂ : O₂.Aff}
    (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) (v : O₁.Vertices) :
    hp.vertexMap (O₁.affVertexHom f₁ v) = O₂.affVertexHom f₂ (hp.vertexMap v) := by
  rcases hd with ⟨x₁, x₂, rfl, rfl, hφ, hsemi⟩
  obtain ⟨s, rfl⟩ := O₁.vertexMk_surjective v
  have hγ₂ : x₂.1.1.1 FreeGroup.cornerWordTwo =
      specialAutConjElem x₁.1.1 * FreeGroup.cornerWordTwo * (specialAutConjElem x₁.1.1)⁻¹ := by
    rw [← hφ]; exact specialAutConjElem_spec x₁.1.1
  rw [O₁.affVertexHom_affMk_vertexMk x₁ (specialAutConjElem_spec x₁.1.1), hp.vertexMap_vertexMk,
    hp.vertexMap_vertexMk, O₂.affVertexHom_affMk_vertexMk x₂ hγ₂,
    hp.map_freeMonodromyHom, hsemi]

/-- Functional vertex equivariance $p_* \circ \Psi_{O_1}(f_1) = \Psi_{O_2}(f_2) \circ p_*$ along
an origami covering $p : O_1 \to O_2$. -/
theorem AffDescendsAlong.vertexMap_comp_affVertexHom {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) {f₁ : O₁.Aff} {f₂ : O₂.Aff}
    (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) :
    hp.vertexMap ∘ O₁.affVertexHom f₁ = O₂.affVertexHom f₂ ∘ hp.vertexMap :=
  funext (hd.vertexMap_affVertexHom hp)

/-- Covering descent preserves relative vertex branching indices:
$e_p(\Psi_{O_1}(f_1)(v)) = e_p(v)$. -/
theorem AffDescendsAlong.vertexBranchingIndex_affVertexHom {O₁ : Origami Sq₁}
    {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p)
    {f₁ : O₁.Aff} {f₂ : O₂.Aff} (hd : AffDescendsAlong O₁ O₂ p f₁ f₂) (v : O₁.Vertices) :
    hp.vertexBranchingIndex (O₁.affVertexHom f₁ v) = hp.vertexBranchingIndex v := by
  rw [IsCovering.vertexBranchingIndex_def, IsCovering.vertexBranchingIndex_def,
    hd.vertexMap_affVertexHom hp v, O₁.vertexRamification_affVertexHom,
    O₂.vertexRamification_affVertexHom]

/-- Universal descent to `Origami.trivial`: along any origami covering $q : O \to E$, every
$f \in \mathrm{Aff}(O)$ descends uniquely to `Origami.trivial.Aff`. -/
theorem existsUnique_affDescendsAlong_trivial {O : Origami Sq₁} {q : Sq₁ → Unit}
    (hq : IsCovering O trivial q) (f : O.Aff) :
    ∃! h : trivial.Aff, AffDescendsAlong O trivial q f h := by
  obtain ⟨x, rfl⟩ := O.affMk_surjective f
  let y : trivial.AffineLiftSubgroup := ⟨(x.1.1, 1), fun w s ↦ rfl⟩
  refine ⟨trivial.affMk y, ⟨x, y, rfl, rfl, rfl, fun s ↦ rfl⟩, fun h' hd' ↦ ?_⟩
  obtain ⟨y', rfl, hφ, hsemi⟩ := hd'.exists_downstairs_of_affMk_eq hq x rfl
  congr 1; apply Subtype.ext; exact Prod.ext hφ.symm (Equiv.ext fun ⟨⟩ ↦ rfl)

/-- **Universal Subdivided-Torus Descent**: for every $m \in \mathbb{N}$ and every origami covering
$q : O \to T_m$ from a connected origami $O$, every $f \in \mathrm{Aff}(O)$ descends uniquely along
$q$ to `f_T : (Origami.torus m).Aff`. -/
theorem existsUnique_affDescendsAlong_torus {O : Origami Sq₁} (hO : O.IsConnected) (m : ℕ)
    {q : Sq₁ → ZMod m × ZMod m} (hq : IsCovering O (torus m) q) (f : O.Aff) :
    ∃! f_T : (torus m).Aff, AffDescendsAlong O (torus m) q f f_T := by
  obtain ⟨s₀⟩ := hO.nonempty
  obtain ⟨x₁, rfl⟩ := O.affMk_surjective f
  let c : Fin 2 → ZMod m :=
    torusSqVec m (q (x₁.1.2 s₀)) -
      ((FreeGroup.specialAutTwoToSL x₁.1.1).1.map (Int.cast : ℤ → ZMod m)).mulVec
        (torusSqVec m (q s₀))
  let τ₂ := torusAffineLiftPerm m (FreeGroup.specialAutTwoToSL x₁.1.1) c
  let x₂ : (torus m).AffineLiftSubgroup := ⟨(x₁.1.1, τ₂),
    ((torus m).mem_affineLiftSubgroup_iff _).mpr
      (isAffineIntertwining_torusAffineLiftPerm m x₁.1.1 c)⟩
  have hbase : τ₂ (q s₀) = q (x₁.1.2 s₀) := (torusSqVec m).injective <| by
    dsimp only [τ₂, torusAffineLiftPerm, Equiv.coe_fn_mk, c]
    rw [Equiv.apply_symm_apply, add_sub_cancel]
  have hd : AffDescendsAlong O (torus m) q (O.affMk x₁) ((torus m).affMk x₂) := by
    refine ⟨x₁, x₂, rfl, rfl, rfl, fun s ↦ ?_⟩
    obtain ⟨w, rfl⟩ := hO.exists_freeMonodromyHom_apply s₀ s
    calc
      q (x₁.1.2 (O.freeMonodromyHom w s₀)) =
          (torus m).freeMonodromyHom (x₁.1.1.1 w) (q (x₁.1.2 s₀)) := by
        rw [x₁.2.map_freeMonodromyHom, hq.map_freeMonodromyHom]
      _ = τ₂ ((torus m).freeMonodromyHom w (q s₀)) := by
        rw [← hbase, ← x₂.2.map_freeMonodromyHom]
      _ = τ₂ (q (O.freeMonodromyHom w s₀)) := by rw [hq.map_freeMonodromyHom]
  have hsurj : Function.Surjective q :=
    @IsCovering.surjective _ _ hO.nonempty _ _ _ hq (isConnected_torus_all m)
  exact ⟨(torus m).affMk x₂, hd, fun h' hd' ↦ (hd.unique_of_surjective hq hsurj hd').symm⟩

/-- The deck transformation subgroup $\mathrm{Deck}(p) := \{\delta \in \mathrm{Aut}(O_1) \mid
p \circ \delta = p\} \le \mathrm{Aut}(O_1)$ of a map $p : \mathrm{Sq}_1 \to \mathrm{Sq}_2$. -/
def deckSubgroup (O₁ : Origami Sq₁) (p : Sq₁ → Sq₂) : Subgroup O₁.autSubgroup where
  carrier := {δ | ∀ s : Sq₁, p (δ.1 s) = p s}
  one_mem' s := rfl
  mul_mem' h₁ h₂ s := (h₁ _).trans (h₂ s)
  inv_mem' {δ} h s := by simpa using (h (δ.1⁻¹ s)).symm

/-- Definitional unfolding of the carrier of `Origami.deckSubgroup`. -/
lemma deckSubgroup_def (O₁ : Origami Sq₁) (p : Sq₁ → Sq₂) :
    (O₁.deckSubgroup p : Set O₁.autSubgroup) = {δ | ∀ s : Sq₁, p (δ.1 s) = p s} := rfl

/-- Membership characterization of `Origami.deckSubgroup`. -/
@[simp, grind =]
lemma mem_deckSubgroup_iff (O₁ : Origami Sq₁) (p : Sq₁ → Sq₂) (δ : O₁.autSubgroup) :
    δ ∈ O₁.deckSubgroup p ↔ ∀ s : Sq₁, p (δ.1 s) = p s := Iff.rfl

/-- An origami covering $p : O_1 \to O_2$ is normal if `O₁.deckSubgroup p` acts pretransitively on
every fiber of $p$. -/
def IsNormalCovering (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) : Prop :=
  IsCovering O₁ O₂ p ∧ ∀ s₁ s₂ : Sq₁, p s₁ = p s₂ → ∃ δ ∈ O₁.deckSubgroup p, δ.1 s₁ = s₂

/-- Definitional unfolding of `IsNormalCovering`. -/
lemma isNormalCovering_def (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) :
    IsNormalCovering O₁ O₂ p =
      (IsCovering O₁ O₂ p ∧
        ∀ s₁ s₂ : Sq₁, p s₁ = p s₂ → ∃ δ ∈ O₁.deckSubgroup p, δ.1 s₁ = s₂) := rfl

/-- Unfolding equivalence for `IsNormalCovering`. -/
@[simp, grind =] lemma isNormalCovering_iff (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂) :
    IsNormalCovering O₁ O₂ p ↔
      IsCovering O₁ O₂ p ∧
        ∀ s₁ s₂ : Sq₁, p s₁ = p s₂ → ∃ δ ∈ O₁.deckSubgroup p, δ.1 s₁ = s₂ := Iff.rfl

/-- **Intermediate Normal-Covering Descent**: in an origami covering tower
$O_X \xrightarrow{p} O_M \xrightarrow{\pi} O_E$ where $O_X$ is connected and $\pi$ is a normal
origami covering, if $f \in \mathrm{Aff}(O_X)$ descends along $\pi \circ p$ to
$h \in \mathrm{Aff}(O_E)$ and some $g_0 \in \mathrm{Aff}(O_M)$ descends along $\pi$ to $h$, then
there exists $g \in \mathrm{Aff}(O_M)$ such that $f$ descends along $p$ to $g$ and $g$ descends
along $\pi$ to $h$. -/
theorem exists_affDescendsAlong_intermediate_of_isNormalCovering
    {OX : Origami Sq₁} {OM : Origami Sq₂} {OE : Origami Sq₃}
    (hX : OX.IsConnected) {p : Sq₁ → Sq₂} {π : Sq₂ → Sq₃}
    (hp : IsCovering OX OM p) (hπ : IsNormalCovering OM OE π)
    {f : OX.Aff} {g₀ : OM.Aff} {h : OE.Aff}
    (hq : AffDescendsAlong OX OE (π ∘ p) f h) (hg₀ : AffDescendsAlong OM OE π g₀ h) :
    ∃ g : OM.Aff, AffDescendsAlong OX OM p f g ∧ AffDescendsAlong OM OE π g h := by
  rcases hq with ⟨xX, xE, rfl, hxE, hφ_XE, hq_semi⟩
  rcases hg₀ with ⟨zM, zE, rfl, hzE, hφ_zME, hz_semi⟩
  obtain ⟨u, hu⟩ := (OE.affMk_eq_iff zE xE).mp (hzE.trans hxE.symm)
  have hxE_eq : xE = zE * OE.innerAffineHom u := by rw [hu, mul_inv_cancel_left]
  let xM : OM.AffineLiftSubgroup := zM * OM.innerAffineHom u
  have hφ_ME : xM.1.1 = xE.1.1 := by
    change zM.1.1 * (OM.innerAffineHom u).1.1 = xE.1.1
    rw [hxE_eq]
    exact congrArg (· * ⟨MulAut.conj u, FreeGroup.conj_mem_specialAutTwo u⟩) hφ_zME
  have hπ_semi : ∀ m : Sq₂, π (xM.1.2 m) = xE.1.2 (π m) := fun m ↦ by
    rw [hxE_eq]
    change π (zM.1.2 (OM.freeMonodromyHom u m)) = zE.1.2 (OE.freeMonodromyHom u (π m))
    rw [hz_semi, hπ.1.map_freeMonodromyHom]
  obtain ⟨s₀⟩ := hX.nonempty
  obtain ⟨δ, hδ_mem, hδ_s₀⟩ := hπ.2 (xM.1.2 (p s₀)) (p (xX.1.2 s₀))
    ((hπ_semi (p s₀)).trans (hq_semi s₀).symm)
  have hδ_π : ∀ m : Sq₂, π (δ.1 m) = π m := (OM.mem_deckSubgroup_iff π δ).mp hδ_mem
  let xδ : OM.AffineLiftSubgroup := ⟨(1, δ.1), (OM.mem_affineLiftSubgroup_iff _).mpr
    ((OM.isAffineIntertwining_one_left_iff δ.1).mpr ((OM.mem_autSubgroup_iff δ.1).mp δ.2))⟩
  let yM : OM.AffineLiftSubgroup := xδ * xM
  have hy_fst : yM.1.1 = xM.1.1 := one_mul xM.1.1
  have hφ_eq : xX.1.1 = yM.1.1 := hφ_XE.trans (hφ_ME.symm.trans hy_fst.symm)
  refine ⟨OM.affMk yM, ⟨xX, yM, rfl, rfl, hφ_eq, fun s ↦ ?_⟩,
    ⟨yM, xE, rfl, hxE, hy_fst.trans hφ_ME, fun m ↦ (hδ_π (xM.1.2 m)).trans (hπ_semi m)⟩⟩
  obtain ⟨w, rfl⟩ := hX.exists_freeMonodromyHom_apply s₀ s
  calc
    p (xX.1.2 (OX.freeMonodromyHom w s₀)) =
        OM.freeMonodromyHom (xX.1.1.1 w) (p (xX.1.2 s₀)) := by
      rw [xX.2.map_freeMonodromyHom, hp.map_freeMonodromyHom]
    _ = OM.freeMonodromyHom (yM.1.1.1 w) (yM.1.2 (p s₀)) := by
      rw [hφ_eq]; exact congrArg _ hδ_s₀.symm
    _ = yM.1.2 (p (OX.freeMonodromyHom w s₀)) := by
      rw [← yM.2.map_freeMonodromyHom, hp.map_freeMonodromyHom]

end CoveringDescent

/-! ### 3. Non-Vacuity Witnesses and Proper Veech Subgroup of the Horizontal Domino -/

section Witnesses

/-- The connected two-square horizontal domino origami `⟨Equiv.swap 0 1, 1⟩` on `Fin 2`. -/
def domino : Origami (Fin 2) := ⟨Equiv.swap 0 1, 1⟩

/-- Definitional unfolding of `Origami.domino`. -/
lemma domino_def : domino = ⟨Equiv.swap 0 1, 1⟩ := rfl

/-- Horizontal gluing permutation of `Origami.domino`. -/
@[simp, grind =] lemma domino_σa : domino.σa = Equiv.swap 0 1 := rfl

/-- Vertical gluing permutation of `Origami.domino`. -/
@[simp, grind =] lemma domino_σb : domino.σb = 1 := rfl

/-- The two-square horizontal domino `Origami.domino` is connected. -/
theorem isConnected_domino : domino.IsConnected := by
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  fin_cases x <;> fin_cases y
  · exact ⟨1, rfl⟩
  · exact ⟨⟨Equiv.swap 0 1, domino.σa_mem_monodromySubgroup⟩, by decide⟩
  · exact ⟨⟨Equiv.swap 0 1, domino.σa_mem_monodromySubgroup⟩, by decide⟩
  · exact ⟨1, rfl⟩

/-- `ModularGroup.S` does not belong to `Origami.domino.veechSubgroup` because `domino.σb = 1`
whereas `domino.σa` is fixed-point-free of order $2$. -/
theorem modularS_notMem_veechSubgroup_domino :
    ModularGroup.S ∉ domino.veechSubgroup := by
  rw [mem_veechSubgroup_iff_exists_lift]
  rintro ⟨φ, τ, hint, hS⟩
  have h1 : FreeGroup.abMatrixTwo φ.1 = ModularGroup.S.1 := by
    simpa using congrArg Subtype.val hS
  let φS : FreeGroup.specialAutTwo :=
    FreeGroup.cpGenB * FreeGroup.cpGenA * FreeGroup.cpGenB
  have hS' : FreeGroup.abMatrixTwo φS.1 = ModularGroup.S.1 := by
    change FreeGroup.abMatrixTwo (FreeGroup.cpAutB * FreeGroup.cpAutA * FreeGroup.cpAutB) =
      (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)
    rw [FreeGroup.abMatrixTwo_mul, FreeGroup.abMatrixTwo_mul, FreeGroup.abMatrixTwo_cpAutB,
      FreeGroup.abMatrixTwo_cpAutA, ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hab : FreeGroup.abMatrixTwo (φS.1⁻¹ * φ.1) = 1 := by
    have hmul := FreeGroup.abMatrixTwo_mul φS.1⁻¹ φ.1
    have hinv := FreeGroup.abMatrixTwo_mul φS.1⁻¹ φS.1
    rw [inv_mul_cancel, FreeGroup.abMatrixTwo_one, hS'] at hinv
    rw [hmul, h1, hinv]
  obtain ⟨u, hu⟩ := FreeGroup.abMatrixTwo_eq_one_iff.mp hab
  have hφ_eq : φ.1 = φS.1 * MulAut.conj u := by
    calc φ.1 = φS.1 * (φS.1⁻¹ * φ.1) := by group
      _ = φS.1 * MulAut.conj u := by rw [hu]
  have hφS_one : φS.1 (FreeGroup.of 1) = (FreeGroup.of 0)⁻¹ := by
    change (FreeGroup.cpAutB * FreeGroup.cpAutA * FreeGroup.cpAutB) (FreeGroup.of 1) = _
    simp only [MulAut.mul_apply, FreeGroup.cpAutB_of_one, FreeGroup.cpAutB_of_zero,
      map_mul, map_inv, FreeGroup.cpAutA_of_one, FreeGroup.cpAutA_of_zero]
    group
  have hact := hint.map_freeMonodromyHom (u⁻¹ * FreeGroup.of 1 * u) 0
  have hφ_eval : φ.1 (u⁻¹ * FreeGroup.of 1 * u) = (FreeGroup.of 0)⁻¹ := by
    rw [hφ_eq, MulAut.mul_apply, MulAut.conj_apply]
    have hcancel : u * (u⁻¹ * FreeGroup.of 1 * u) * u⁻¹ = FreeGroup.of 1 := by group
    rw [hcancel, hφS_one]
  rw [hφ_eval] at hact
  have hlhs : domino.freeMonodromyHom (u⁻¹ * FreeGroup.of 1 * u) = 1 := by
    simp
  rw [hlhs, Equiv.Perm.one_apply, map_inv, freeMonodromyHom_of_zero, domino_σa] at hact
  have hne : (Equiv.swap (0 : Fin 2) 1)⁻¹ (τ 0) ≠ τ 0 := by
    rcases Fin.exists_fin_two.mp ⟨τ 0, rfl⟩ with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  exact hne hact.symm

/-- Non-tautology witness: the Veech group `Origami.domino.veechSubgroup` is a proper subgroup of
$\mathrm{SL}_2(\mathbb{Z})$. -/
theorem veechSubgroup_domino_ne_top : domino.veechSubgroup ≠ ⊤ := fun htop ↦
  modularS_notMem_veechSubgroup_domino (htop ▸ Subgroup.mem_top ModularGroup.S)

/-- Positive non-vacuity witness for `Origami.IsAffineIntertwining` on a nontrivial carrier. -/
theorem exists_nontrivial_isAffineIntertwining :
    ∃ Sq : Type, Nontrivial Sq ∧ ∃ (O : Origami Sq)
      (φ : MulAut (FreeGroup (Fin 2))) (τ : Equiv.Perm Sq),
      φ ≠ 1 ∧ τ ≠ 1 ∧ O.IsAffineIntertwining φ τ := by
  let τ := torusAffineLiftPerm 2 (FreeGroup.specialAutTwoToSL FreeGroup.cpGenA) 0
  refine ⟨ZMod 2 × ZMod 2, inferInstance, torus 2, FreeGroup.cpAutA, τ, ?_, ?_,
    isAffineIntertwining_torusAffineLiftPerm 2 FreeGroup.cpGenA 0⟩
  · intro h
    have h0 := congrArg (fun ψ : MulAut (FreeGroup (Fin 2)) ↦
      FreeGroup.expVecTwo (ψ (FreeGroup.of 0)) 1) h
    simp at h0
  · intro h
    have hp : τ (0, 1) = (0, 1) := by rw [h]; rfl
    have hfst : (τ (0, 1)).1 = 1 := by
      change (((FreeGroup.specialAutTwoToSL FreeGroup.cpGenA).1.map
        (Int.cast : ℤ → ZMod 2)).mulVec (torusSqVec 2 (0, 1)) + 0) 1 = 1
      simp [torusSqVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hp] at hfst
    exact absurd hfst (by decide)

/-- Negative non-tautology witness for `Origami.IsAffineIntertwining` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isAffineIntertwining :
    ∃ Sq : Type, Nontrivial Sq ∧ ∃ (O : Origami Sq)
      (φ : MulAut (FreeGroup (Fin 2))) (τ : Equiv.Perm Sq), ¬ O.IsAffineIntertwining φ τ := by
  refine ⟨Fin 2, inferInstance, domino, FreeGroup.nielsenSwap, 1, fun h ↦ ?_⟩
  have h0 := ((domino.isAffineIntertwining_iff _ _).mp h).1 0
  simp at h0

private noncomputable def cpATorusTwoAff : (torus 2).Aff :=
  (torus 2).affMk
    ⟨(FreeGroup.cpGenA, torusAffineLiftPerm 2 (FreeGroup.specialAutTwoToSL FreeGroup.cpGenA) 0),
      ((torus 2).mem_affineLiftSubgroup_iff _).mpr
        (isAffineIntertwining_torusAffineLiftPerm 2 FreeGroup.cpGenA 0)⟩

private lemma affDerivative_cpATorusTwoAff_ne_one :
    (torus 2).affDerivative cpATorusTwoAff ≠ 1 := fun hd ↦ by
  have h10 : ((torus 2).affDerivative cpATorusTwoAff).1 1 0 = 0 := by rw [hd]; rfl
  have h10' : ((torus 2).affDerivative cpATorusTwoAff).1 1 0 = 1 := by
    simp [cpATorusTwoAff]
  omega

/-- Positive non-vacuity witness for `Origami.AffDescendsAlong` between nontrivial origamis. -/
theorem exists_nontrivial_affDescendsAlong :
    ∃ Sq₁ Sq₂ : Type, Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂)
        (f₁ : O₁.Aff) (f₂ : O₂.Aff),
        ¬ Function.Injective p ∧ IsCovering O₁ O₂ p ∧ f₁ ≠ 1 ∧ AffDescendsAlong O₁ O₂ p f₁ f₂ := by
  let O₁ : Origami (Fin 2 × (ZMod 2 × ZMod 2)) :=
    ⟨Equiv.prodCongr (Equiv.refl _) (torusσa 2), Equiv.prodCongr (Equiv.refl _) (torusσb 2)⟩
  let τ₁ := Equiv.prodCongr (Equiv.refl (Fin 2))
    (torusAffineLiftPerm 2 (FreeGroup.specialAutTwoToSL FreeGroup.cpGenA) 0)
  have hint : O₁.IsAffineIntertwining FreeGroup.cpAutA τ₁ := by
    have h₂ := ((torus 2).isAffineIntertwining_iff _ _).mp
      (isAffineIntertwining_torusAffineLiftPerm 2 FreeGroup.cpGenA 0)
    rw [isAffineIntertwining_iff]
    refine ⟨fun ⟨a, r, c⟩ ↦ ?_, fun ⟨a, r, c⟩ ↦ ?_⟩
    · have h20 := h₂.1 (r, c)
      rw [FreeGroup.coe_cpGenA] at h20
      rw [FreeGroup.cpAutA_of_zero, map_mul, freeMonodromyHom_of_zero, freeMonodromyHom_of_one,
        Equiv.Perm.mul_apply] at h20 ⊢
      exact congrArg (Prod.mk a) h20
    · have h21 := h₂.2 (r, c)
      rw [FreeGroup.coe_cpGenA] at h21
      rw [FreeGroup.cpAutA_of_one, freeMonodromyHom_of_one] at h21 ⊢
      exact congrArg (Prod.mk a) h21
  let x₁ : O₁.AffineLiftSubgroup :=
    ⟨(FreeGroup.cpGenA, τ₁), (O₁.mem_affineLiftSubgroup_iff _).mpr hint⟩
  let x₂ : (torus 2).AffineLiftSubgroup :=
    ⟨(FreeGroup.cpGenA, torusAffineLiftPerm 2 (FreeGroup.specialAutTwoToSL FreeGroup.cpGenA) 0),
      ((torus 2).mem_affineLiftSubgroup_iff _).mpr
        (isAffineIntertwining_torusAffineLiftPerm 2 FreeGroup.cpGenA 0)⟩
  refine ⟨Fin 2 × (ZMod 2 × ZMod 2), ZMod 2 × ZMod 2, inferInstance, inferInstance,
    O₁, torus 2, Prod.snd, O₁.affMk x₁, cpATorusTwoAff,
    fun hinj ↦ absurd (congrArg Prod.fst (@hinj (0, (0, 0)) (1, (0, 0)) rfl)) (by decide),
    ⟨fun ⟨a, r, c⟩ ↦ rfl, fun ⟨a, r, c⟩ ↦ rfl⟩, fun h ↦ ?_,
    ⟨x₁, x₂, rfl, rfl, rfl, fun ⟨a, q⟩ ↦ rfl⟩⟩
  have hd : O₁.affDerivative (O₁.affMk x₁) = (torus 2).affDerivative cpATorusTwoAff := rfl
  exact affDerivative_cpATorusTwoAff_ne_one (by rw [← hd, h, map_one])

/-- Negative non-tautology witness for `Origami.AffDescendsAlong` between nontrivial origamis. -/
theorem exists_nontrivial_not_affDescendsAlong :
    ∃ Sq₁ Sq₂ : Type, Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (p : Sq₁ → Sq₂)
        (f₁ : O₁.Aff) (f₂ : O₂.Aff),
        IsCovering O₁ O₂ p ∧ ¬ AffDescendsAlong O₁ O₂ p f₁ f₂ := by
  refine ⟨ZMod 2 × ZMod 2, ZMod 2 × ZMod 2, inferInstance, inferInstance,
    torus 2, torus 2, _root_.id, 1, cpATorusTwoAff, IsCovering.id _, fun hd ↦ ?_⟩
  have hder := hd.affDerivative_eq
  rw [map_one] at hder
  exact affDerivative_cpATorusTwoAff_ne_one hder.symm

/-- Positive non-vacuity witness for `Origami.IsNormalCovering` between nontrivial origamis. -/
theorem exists_nontrivial_isNormalCovering :
    ∃ Sq₁ Sq₂ : Type, Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (π : Sq₁ → Sq₂),
        ¬ Function.Injective π ∧ IsNormalCovering O₁ O₂ π := by
  let O₁ : Origami (Fin 2 × Fin 2) := ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1), 1⟩
  refine ⟨Fin 2 × Fin 2, Fin 2, inferInstance, inferInstance, O₁, domino, Prod.snd, ?_, ?_⟩
  · intro hinj; exact absurd (congrArg Prod.fst (@hinj (0, 0) (1, 0) rfl)) (by decide)
  · refine ⟨⟨fun ⟨a, b⟩ ↦ rfl, fun ⟨a, b⟩ ↦ rfl⟩, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hb ↦ ?_⟩
    dsimp at hb; subst hb
    let δ : O₁.autSubgroup :=
      ⟨Equiv.prodCongr (Equiv.swap a₁ a₂) (Equiv.refl _),
        ⟨fun ⟨a, b⟩ ↦ rfl, fun ⟨a, b⟩ ↦ rfl⟩⟩
    refine ⟨δ, fun ⟨a, b⟩ ↦ rfl, ?_⟩
    ext <;> simp [δ]

/-- Negative non-tautology witness for `Origami.IsNormalCovering` between nontrivial origamis. -/
theorem exists_nontrivial_not_isNormalCovering :
    ∃ Sq₁ Sq₂ : Type, Nontrivial Sq₁ ∧ Nontrivial Sq₂ ∧
      ∃ (O₁ : Origami Sq₁) (O₂ : Origami Sq₂) (π : Sq₁ → Sq₂),
        IsCovering O₁ O₂ π ∧ ¬ IsNormalCovering O₁ O₂ π := by
  let O₁ : Origami (Fin 3 × Fin 2) :=
    ⟨Equiv.prodCongr (Equiv.swap 0 1) (Equiv.swap 0 1),
      Equiv.prodCongr (Equiv.swap 0 2) (Equiv.refl _)⟩
  have hcov : IsCovering O₁ domino Prod.snd := ⟨fun ⟨a, b⟩ ↦ rfl, fun ⟨a, b⟩ ↦ rfl⟩
  refine ⟨Fin 3 × Fin 2, Fin 2, inferInstance, inferInstance, O₁, domino, Prod.snd, hcov,
    fun hn ↦ ?_⟩
  obtain ⟨δ, hδ_mem, h01⟩ := hn.2 (0, 0) (1, 0) rfl
  have hb := ((O₁.mem_autSubgroup_iff δ.1).mp δ.2).2 (0, 0)
  have hb0 : O₁.σb (0, 0) = (2, 0) := by ext <;> decide
  have hb1 : O₁.σb (1, 0) = (1, 0) := by ext <;> decide
  rw [hb0, h01, hb1, ← h01] at hb
  exact absurd (congrArg Prod.fst (δ.1.injective hb)) (by decide)

end Witnesses

end Origami

end Dynamics
