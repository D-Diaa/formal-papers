module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CartanMatrix.Coxeter
public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.ProjectiveQuotient.GradedMod
public import Mathlib.RingTheory.Idempotents

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Basis

/-!
# Canonical Tilting Graded Module, Endomorphism Algebra, and Cartan Hom-Rank Bridge

For a commutative ring `k`, weights `p : Fin (n + 2) → ℕ`, and parameters `lam : Fin n → k`, we
construct Geigle and Lenzing's canonical tilting graded module
$T(\mathbf{p}, \boldsymbol{\lambda}) = \bigoplus_{u \in I_{\mathrm{can}}(\mathbf{p})}
S(\mathbf{p}, \boldsymbol{\lambda})(u)$ in
$\mathrm{Gr}_{\mathbb{L}(\mathbf{p})}(S(\mathbf{p}, \boldsymbol{\lambda}))$, its poset-triangular
endomorphism $k$-algebra $\Lambda_{\mathrm{end}}(\mathbf{p}, \boldsymbol{\lambda})$ with elementary
matrix units, diagonal idempotents, and component extraction, and the Cartan Hom-rank bridge
identifying homogeneous Hom-space ranks with `canonicalCartanMatrix p`.

## Main declarations

* `AlgebraicGeometry.WeightedCoordAlg.canonicalSummand`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalTiltingObj`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalTiltingObjIsoInterval`
* `AlgebraicGeometry.WeightedCoordAlg.CanonicalEndAlg`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalEndElem`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalEndElemLinear`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalEndIdempotent`,
  `AlgebraicGeometry.WeightedCoordAlg.completeOrthogonalIdempotents_canonicalEndIdempotent`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalEndComponent`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalEndMatrixEquiv`,
  `AlgebraicGeometry.WeightedCoordAlg.coe_canonicalEndComponent_mul_of_pos`
* `AlgebraicGeometry.WeightedCoordAlg.cartanEntryNat`,
  `AlgebraicGeometry.WeightedCoordAlg.pieceSubBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.finrank_piece_sub_eq_canonicalCartanMatrix`,
  `AlgebraicGeometry.WeightedCoordAlg.finrank_lineHom_eq_canonicalCartanMatrix`
-/

public section

namespace AlgebraicGeometry

open CategoryTheory StringGroup

universe u

namespace WeightedCoordAlg

section CanonicalEndAlg

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Summand family $u \mapsto S(\mathbf{p}, \boldsymbol{\lambda})(u)$ in `GradedMod p lam`. -/
noncomputable abbrev canonicalSummand (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (u : CanonicalIndex p) : GradedMod.{u} p lam := lineObj p lam u.toStringGroup

/-- Canonical tilting graded module $T(\mathbf{p}, \boldsymbol{\lambda}) =
\bigoplus_{u \in I_{\mathrm{can}}(\mathbf{p})} S(\mathbf{p}, \boldsymbol{\lambda})(u)$. -/
noncomputable abbrev canonicalTiltingObj (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    GradedMod.{u} p lam := GradedMod.directSumObj (canonicalSummand p lam)

/-- Direct isomorphism of `canonicalTiltingObj p lam` with the interval-indexed direct sum. -/
noncomputable def canonicalTiltingObjIsoInterval {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) : canonicalTiltingObj p lam ≅ GradedMod.directSumObj
      fun y : { y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p } ↦ lineObj p lam y.1 := by
  classical
  let e := canonicalIndexEquiv hp
  let M : CanonicalIndex p → GradedMod.{u} p lam := canonicalSummand p lam
  let N : { y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p } → GradedMod.{u} p lam :=
    fun y ↦ lineObj p lam y.1
  have hMN : ∀ u : CanonicalIndex p, M u = N (e u) := fun u ↦
    congrArg (lineObj p lam) (canonicalIndexEquiv_apply_coe hp u).symm
  refine ⟨∑ u, GradedMod.directSumπ M u ≫ eqToHom (hMN u) ≫ GradedMod.directSumι N (e u),
    ∑ u, GradedMod.directSumπ N (e u) ≫ eqToHom (hMN u).symm ≫ GradedMod.directSumι M u, ?_, ?_⟩
  · simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (GradedMod.sum_directSumπ_comp_directSumι M)
    rw [Fintype.sum_eq_single u (fun v hvu ↦ by
      rw [← Category.assoc (GradedMod.directSumι N (e u)),
        GradedMod.directSumι_comp_directSumπ_of_ne N (e.injective.ne hvu.symm)]
      simp), ← Category.assoc (GradedMod.directSumι N (e u)),
      GradedMod.directSumι_comp_directSumπ_same, Category.id_comp, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  · let _ : Fintype { y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p } := Fintype.ofEquiv _ e
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
      ((Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans (GradedMod.sum_directSumπ_comp_directSumι N))
    rw [Fintype.sum_eq_single u (fun v hvu ↦ by
      rw [← Category.assoc (GradedMod.directSumι M u),
        GradedMod.directSumι_comp_directSumπ_of_ne M hvu.symm]; simp),
      ← Category.assoc (GradedMod.directSumι M u), GradedMod.directSumι_comp_directSumπ_same,
      Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Canonical graded endomorphism $k$-algebra $\Lambda_{\mathrm{end}}(p, \lambda)$. -/
noncomputable abbrev CanonicalEndAlg (p : Fin (n + 2) → ℕ) (lam : Fin n → k) : Type u :=
  CategoryTheory.End (canonicalTiltingObj p lam)

/-- Elementary summand endomorphism $E_{v, u}(s) \in \Lambda_{\mathrm{end}}(p, \lambda)$. -/
noncomputable def canonicalEndElem {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    CanonicalEndAlg p lam :=
  CategoryTheory.End.of (GradedMod.directSumπ (canonicalSummand p lam) u ≫
    mulLineHom p lam u.toStringGroup v.toStringGroup s ≫
    GradedMod.directSumι (canonicalSummand p lam) v)

/-- Definitional unfolding of `canonicalEndElem`. -/
theorem canonicalEndElem_def {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem v u s = CategoryTheory.End.of (GradedMod.directSumπ (canonicalSummand p lam) u
      ≫ mulLineHom p lam u.toStringGroup v.toStringGroup s
      ≫ GradedMod.directSumι (canonicalSummand p lam) v) := by rfl

/-- Underlying graded-module endomorphism of `canonicalEndElem v u s`. -/
@[simp, grind =] theorem canonicalEndElem_asHom {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    (canonicalEndElem v u s).asHom = GradedMod.directSumπ (canonicalSummand p lam) u ≫
      mulLineHom p lam u.toStringGroup v.toStringGroup s ≫
      GradedMod.directSumι (canonicalSummand p lam) v := by rfl

/-- $k$-linear embedding $s \mapsto E_{v, u}(s)$ into `CanonicalEndAlg p lam`. -/
noncomputable def canonicalEndElemLinear {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) :
    piece p lam (v.toStringGroup - u.toStringGroup) →ₗ[k] CanonicalEndAlg p lam where
  toFun := canonicalEndElem v u
  map_add' s₁ s₂ := by
    ext : 1; change GradedMod.directSumπ _ u ≫ _ ≫ _ =
      (canonicalEndElem v u s₁).asHom + (canonicalEndElem v u s₂).asHom
    simp only [canonicalEndElem_asHom, ← lineHomLinearEquiv_symm_apply, map_add,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c s := by
    ext : 1; change GradedMod.directSumπ _ u ≫ _ ≫ _ = c • (canonicalEndElem v u s).asHom
    simp only [canonicalEndElem_asHom, ← lineHomLinearEquiv_symm_apply, map_smul,
      Linear.smul_comp, Linear.comp_smul]

/-- Evaluation of `canonicalEndElemLinear v u` at `s`. -/
@[simp, grind =] theorem canonicalEndElemLinear_apply {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElemLinear v u s = canonicalEndElem v u s := by rfl

/-- `canonicalEndElem v u 0 = 0`. -/
@[simp, grind =] theorem canonicalEndElem_zero {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) : canonicalEndElem (p := p) (lam := lam) v u 0 = 0 :=
  map_zero (canonicalEndElemLinear v u)

/-- Additivity of `canonicalEndElem v u`. -/
theorem canonicalEndElem_add {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (s₁ s₂ : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem v u (s₁ + s₂) = canonicalEndElem v u s₁ + canonicalEndElem v u s₂ :=
  map_add (canonicalEndElemLinear v u) s₁ s₂

/-- $k$-linearity of `canonicalEndElem v u` under scalar multiplication. -/
theorem canonicalEndElem_smul {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (c : k) (v u : CanonicalIndex p) (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem v u (c • s) = c • canonicalEndElem v u s :=
  map_smul (canonicalEndElemLinear v u) c s

/-- Negation rule for `canonicalEndElem v u`. -/
theorem canonicalEndElem_neg {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem v u (-s) = -canonicalEndElem v u s :=
  map_neg (canonicalEndElemLinear v u) s

/-- Elementary matrix multiplication rule $E_{w, v}(t) \cdot E_{v, u}(s) = E_{w, u}(t \cdot s)$. -/
@[simp, grind =] theorem canonicalEndElem_mul_same {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (w v u : CanonicalIndex p) (t : piece p lam (w.toStringGroup - v.toStringGroup))
    (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem w v t * canonicalEndElem v u s = canonicalEndElem w u ⟨t.1 * s.1, by
      have h := mul_mem_piece p lam t.2 s.2
      rwa [show (w.toStringGroup - v.toStringGroup) + (v.toStringGroup - u.toStringGroup) =
        w.toStringGroup - u.toStringGroup by abel] at h⟩ := by
  ext : 1; simp only [End.mul_asHom, canonicalEndElem_asHom, Category.assoc]
  rw [← Category.assoc (GradedMod.directSumι _ v), GradedMod.directSumι_comp_directSumπ_same,
    Category.id_comp, ← Category.assoc (mulLineHom p lam u.toStringGroup v.toStringGroup s),
    mulLineHom_comp]

/-- Elementary matrix orthogonality $E_{w, v'}(t) \cdot E_{v, u}(s) = 0$ when $v' \neq v$. -/
@[simp, grind =] theorem canonicalEndElem_mul_of_ne {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    {w v' v u : CanonicalIndex p} (hvv' : v' ≠ v)
    (t : piece p lam (w.toStringGroup - v'.toStringGroup))
    (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem w v' t * canonicalEndElem v u s = 0 := by
  ext : 1; simp only [End.mul_asHom, canonicalEndElem_asHom, Category.assoc]
  rw [← Category.assoc (GradedMod.directSumι _ v),
    GradedMod.directSumι_comp_directSumπ_of_ne _ hvv'.symm,
    Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]; rfl

/-- Diagonal summand idempotent $E_{u, u}(1) \in \Lambda_{\mathrm{end}}(p, \lambda)$. -/
noncomputable def canonicalEndIdempotent (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (u : CanonicalIndex p) : CanonicalEndAlg p lam :=
  canonicalEndElem u u ⟨1, by rw [sub_self]; exact one_mem_piece_zero p lam⟩

/-- Definitional unfolding of `canonicalEndIdempotent`. -/
theorem canonicalEndIdempotent_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (u : CanonicalIndex p) : canonicalEndIdempotent p lam u =
      canonicalEndElem u u ⟨1, by rw [sub_self]; exact one_mem_piece_zero p lam⟩ := by rfl

/-- Underlying graded-module endomorphism of `canonicalEndIdempotent p lam u`. -/
@[simp, grind =] theorem canonicalEndIdempotent_asHom (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (u : CanonicalIndex p) : (canonicalEndIdempotent p lam u).asHom =
      GradedMod.directSumπ (canonicalSummand p lam) u ≫
        GradedMod.directSumι (canonicalSummand p lam) u := by
  rw [canonicalEndIdempotent_def, canonicalEndElem_asHom, mulLineHom_one, Category.id_comp]

/-- Idempotence of `canonicalEndIdempotent p lam u`. -/
@[simp, grind =] theorem canonicalEndIdempotent_mul_self (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (u : CanonicalIndex p) : canonicalEndIdempotent p lam u * canonicalEndIdempotent p lam u =
      canonicalEndIdempotent p lam u := by simp [canonicalEndIdempotent_def]

/-- Orthogonality of distinct diagonal idempotents in `CanonicalEndAlg p lam`. -/
@[simp, grind =] theorem canonicalEndIdempotent_mul_of_ne (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    {u v : CanonicalIndex p} (huv : u ≠ v) :
    canonicalEndIdempotent p lam u * canonicalEndIdempotent p lam v = 0 :=
  canonicalEndElem_mul_of_ne huv _ _

/-- Completeness relation $\sum_u E_{u, u}(1) = 1$ in `CanonicalEndAlg p lam`. -/
theorem sum_canonicalEndIdempotent (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    ∑ u : CanonicalIndex p, canonicalEndIdempotent p lam u = 1 := by
  ext : 1
  have hsum : (∑ u : CanonicalIndex p, canonicalEndIdempotent p lam u).asHom =
      ∑ u : CanonicalIndex p, (canonicalEndIdempotent p lam u).asHom :=
    map_sum (End.linearEquiv (R := k)).toAddMonoidHom (canonicalEndIdempotent p lam) Finset.univ
  rw [hsum]; simp only [canonicalEndIdempotent_asHom, End.one_asHom]
  exact GradedMod.sum_directSumπ_comp_directSumι (canonicalSummand p lam)

/-- The diagonal idempotents $E_{u, u}(1)$ form `CompleteOrthogonalIdempotents`. -/
theorem completeOrthogonalIdempotents_canonicalEndIdempotent (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) : CompleteOrthogonalIdempotents (canonicalEndIdempotent p lam) :=
  ⟨⟨canonicalEndIdempotent_mul_self p lam, fun _ _ ↦ canonicalEndIdempotent_mul_of_ne p lam⟩,
    sum_canonicalEndIdempotent p lam⟩

/-- Left absorption of the target idempotent $E_{v, v}(1)$ by $E_{v, u}(s)$. -/
@[simp, grind =] theorem canonicalEndIdempotent_mul_canonicalEndElem (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (v u : CanonicalIndex p)
    (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndIdempotent p lam v * canonicalEndElem v u s = canonicalEndElem v u s := by
  rw [canonicalEndIdempotent_def, canonicalEndElem_mul_same]
  exact congrArg _ (Subtype.ext (one_mul _))

/-- Right absorption of the source idempotent $E_{u, u}(1)$ by $E_{v, u}(s)$. -/
@[simp, grind =] theorem canonicalEndElem_mul_canonicalEndIdempotent (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (v u : CanonicalIndex p)
    (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndElem v u s * canonicalEndIdempotent p lam u = canonicalEndElem v u s := by
  rw [canonicalEndIdempotent_def, canonicalEndElem_mul_same]
  exact congrArg _ (Subtype.ext (mul_one _))

/-- Extracts the $(v, u)$-matrix entry $F_{v, u} \in S(p, \lambda)_{v - u}$. -/
noncomputable def canonicalEndComponent {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) :
    CanonicalEndAlg p lam →ₗ[k] piece p lam (v.toStringGroup - u.toStringGroup) where
  toFun F := lineHomLinearEquiv p lam u.toStringGroup v.toStringGroup
    (GradedMod.directSumι (canonicalSummand p lam) u ≫ F.asHom ≫
      GradedMod.directSumπ (canonicalSummand p lam) v)
  map_add' F G := by
    change lineHomLinearEquiv _ _ _ _ (_ ≫ (F.asHom + G.asHom) ≫ _) = _
    rw [Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' c F := by
    change lineHomLinearEquiv _ _ _ _ (_ ≫ (c • F.asHom) ≫ _) = _
    rw [Linear.smul_comp, Linear.comp_smul, map_smul]; rfl

/-- Evaluation of `canonicalEndComponent v u F` via `lineHomLinearEquiv`. -/
theorem canonicalEndComponent_apply {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (v u : CanonicalIndex p) (F : CanonicalEndAlg p lam) :
    canonicalEndComponent v u F = lineHomLinearEquiv p lam u.toStringGroup v.toStringGroup
      (GradedMod.directSumι (canonicalSummand p lam) u ≫ F.asHom ≫
        GradedMod.directSumπ (canonicalSummand p lam) v) := by rfl

/-- Extracting the $(v, u)$-component of $E_{v, u}(s)$ recovers `s`. -/
@[simp, grind =] theorem canonicalEndComponent_canonicalEndElem_same {p : Fin (n + 2) → ℕ}
    {lam : Fin n → k} (v u : CanonicalIndex p)
    (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndComponent v u (canonicalEndElem v u s) = s := by
  rw [canonicalEndComponent_apply, canonicalEndElem_asHom]; simp only [Category.assoc]
  rw [GradedMod.directSumι_comp_directSumπ_same, Category.comp_id,
    ← Category.assoc (GradedMod.directSumι _ u), GradedMod.directSumι_comp_directSumπ_same,
    Category.id_comp, ← lineHomLinearEquiv_symm_apply]
  exact (lineHomLinearEquiv p lam u.toStringGroup v.toStringGroup).apply_symm_apply s

/-- Extracting any component $(v', u') \neq (v, u)$ of $E_{v, u}(s)$ gives `0`. -/
theorem canonicalEndComponent_canonicalEndElem_of_ne {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    {v u v' u' : CanonicalIndex p} (h : (v', u') ≠ (v, u))
    (s : piece p lam (v.toStringGroup - u.toStringGroup)) :
    canonicalEndComponent v' u' (canonicalEndElem v u s) = 0 := by
  rw [canonicalEndComponent_apply, canonicalEndElem_asHom]; simp only [Category.assoc]
  by_cases hu : u' = u
  · subst hu; rw [GradedMod.directSumι_comp_directSumπ_of_ne _ (fun hv ↦ h (Prod.ext hv.symm rfl)),
      Limits.comp_zero, Limits.comp_zero, Limits.comp_zero, map_zero]
  · rw [← Category.assoc (GradedMod.directSumι _ u'),
      GradedMod.directSumι_comp_directSumπ_of_ne _ hu, Limits.zero_comp, map_zero]

/-- Reconstructs $F \in \Lambda_{\mathrm{end}}(p, \lambda)$ as $\sum_{v, u} E_{v, u}(F_{v, u})$. -/
theorem sum_canonicalEndElem_canonicalEndComponent {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (F : CanonicalEndAlg p lam) :
    (∑ v : CanonicalIndex p, ∑ u : CanonicalIndex p,
      canonicalEndElem v u (canonicalEndComponent v u F)) = F := by
  calc
    (∑ v, ∑ u, canonicalEndElem v u (canonicalEndComponent v u F))
      = ∑ v, ∑ u, canonicalEndIdempotent p lam v * F * canonicalEndIdempotent p lam u := by
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_; ext : 1
        simp only [canonicalEndElem_asHom, canonicalEndComponent_apply, End.mul_asHom,
          canonicalEndIdempotent_asHom, Category.assoc]
        have hev := (lineHomLinearEquiv p lam u.toStringGroup v.toStringGroup).symm_apply_apply
          (GradedMod.directSumι (canonicalSummand p lam) u ≫ F.asHom ≫
            GradedMod.directSumπ (canonicalSummand p lam) v)
        rw [lineHomLinearEquiv_symm_apply] at hev; rw [hev]; simp only [Category.assoc]
    _ = (∑ v, canonicalEndIdempotent p lam v) * F * (∑ u, canonicalEndIdempotent p lam u) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    _ = F := by rw [sum_canonicalEndIdempotent, one_mul, mul_one]

/-- Poset-triangular matrix $k$-module decomposition of `CanonicalEndAlg p lam`. -/
noncomputable def canonicalEndMatrixEquiv (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    CanonicalEndAlg p lam ≃ₗ[k]
      ∀ x : CanonicalIndex p × CanonicalIndex p,
        piece p lam (x.1.toStringGroup - x.2.toStringGroup) where
  toFun F x := canonicalEndComponent x.1 x.2 F
  invFun M := ∑ x : CanonicalIndex p × CanonicalIndex p, canonicalEndElem x.1 x.2 (M x)
  left_inv F := by
    dsimp only; rw [Fintype.sum_prod_type]; exact sum_canonicalEndElem_canonicalEndComponent F
  right_inv M := funext fun ⟨v, u⟩ ↦ by
    change canonicalEndComponent v u (∑ x, canonicalEndElem x.1 x.2 (M x)) = M (v, u)
    rw [map_sum, Fintype.sum_eq_single (v, u)]
    · exact canonicalEndComponent_canonicalEndElem_same v u (M (v, u))
    · intro ⟨v', u'⟩ hne; exact canonicalEndComponent_canonicalEndElem_of_ne hne.symm (M (v', u'))
  map_add' F G := funext fun x ↦ map_add (canonicalEndComponent x.1 x.2) F G
  map_smul' c F := funext fun x ↦ map_smul (canonicalEndComponent x.1 x.2) c F

/-- Forward evaluation of `canonicalEndMatrixEquiv p lam`. -/
@[simp, grind =] theorem canonicalEndMatrixEquiv_apply (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (F : CanonicalEndAlg p lam) (x : CanonicalIndex p × CanonicalIndex p) :
    canonicalEndMatrixEquiv p lam F x = canonicalEndComponent x.1 x.2 F := by rfl

/-- Inverse evaluation of `(canonicalEndMatrixEquiv p lam).symm`. -/
@[simp, grind =] theorem canonicalEndMatrixEquiv_symm_apply (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (M : ∀ x : CanonicalIndex p × CanonicalIndex p,
      piece p lam (x.1.toStringGroup - x.2.toStringGroup)) :
    (canonicalEndMatrixEquiv p lam).symm M =
      ∑ x : CanonicalIndex p × CanonicalIndex p, canonicalEndElem x.1 x.2 (M x) := by rfl

/-- Off-poset vanishing of `canonicalEndComponent v u F` off the effective cone order. -/
theorem canonicalEndComponent_eq_zero_of_not_toStringGroup_le {p : Fin (n + 2) → ℕ}
    {lam : Fin n → k} {v u : CanonicalIndex p} (huv : ¬ u.toStringGroup ≤ v.toStringGroup)
    (F : CanonicalEndAlg p lam) : canonicalEndComponent v u F = 0 :=
  Subtype.ext ((Submodule.mem_bot k).mp
    (piece_sub_eq_bot_of_not_le (p := p) lam huv ▸ (canonicalEndComponent v u F).2))

/-- Matrix multiplication formula $(F \cdot G)_{z, x} = \sum_{y} F_{z, y} \cdot G_{y, x}$. -/
theorem coe_canonicalEndComponent_mul {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    (z x : CanonicalIndex p) (F G : CanonicalEndAlg p lam) :
    (canonicalEndComponent z x (F * G) : WeightedCoordAlg p lam) =
      ∑ y : CanonicalIndex p, (canonicalEndComponent z y F : WeightedCoordAlg p lam) *
        (canonicalEndComponent y x G : WeightedCoordAlg p lam) := by
  rw [canonicalEndComponent_apply, End.mul_asHom]
  have hmid : GradedMod.directSumι (canonicalSummand p lam) x ≫ (G.asHom ≫ F.asHom) ≫
      GradedMod.directSumπ (canonicalSummand p lam) z = ∑ y : CanonicalIndex p,
        (GradedMod.directSumι _ x ≫ G.asHom ≫ GradedMod.directSumπ _ y) ≫
          (GradedMod.directSumι _ y ≫ F.asHom ≫ GradedMod.directSumπ _ z) := by
    rw [show G.asHom ≫ F.asHom = G.asHom ≫ 𝟙 (canonicalTiltingObj p lam) ≫ F.asHom by simp,
      ← GradedMod.sum_directSumπ_comp_directSumι (canonicalSummand p lam)]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [hmid, map_sum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun y _ ↦ coe_lineHomLinearEquiv_comp p lam _ _

/-- Poset-triangular product $(F \cdot G)_{z, x} = \sum_{x \le y \le z} F_{z, y} G_{y, x}$. -/
theorem coe_canonicalEndComponent_mul_of_pos {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    {lam : Fin n → k} (z x : CanonicalIndex p) (F G : CanonicalEndAlg p lam) :
    (canonicalEndComponent z x (F * G) : WeightedCoordAlg p lam) =
      ∑ y ∈ Finset.univ.filter (fun y : CanonicalIndex p ↦ x ≤ y ∧ y ≤ z),
        (canonicalEndComponent z y F : WeightedCoordAlg p lam) *
          (canonicalEndComponent y x G : WeightedCoordAlg p lam) := by
  rw [coe_canonicalEndComponent_mul]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_).symm
  rw [Finset.mem_filter] at hy
  rcases not_and_or.mp (fun h ↦ hy ⟨Finset.mem_univ y, h⟩) with hxy | hyz
  · rw [canonicalEndComponent_eq_zero_of_not_toStringGroup_le
      (mt (CanonicalIndex.toStringGroup_le_iff hp).mp hxy), ZeroMemClass.coe_zero, mul_zero]
  · rw [canonicalEndComponent_eq_zero_of_not_toStringGroup_le
      (mt (CanonicalIndex.toStringGroup_le_iff hp).mp hyz), ZeroMemClass.coe_zero, zero_mul]

/-- Natural-number entry `(canonicalCartanMatrix p u v).toNat` on `CanonicalIndex p`. -/
abbrev cartanEntryNat {t : ℕ} (p : Fin t → ℕ) : CanonicalIndex p → CanonicalIndex p → ℕ
  | .zero, .zero => 1 | .zero, .arm _ _ => 1 | .zero, .top => 2
  | .arm i s₁, .arm j s₂ => if i = j ∧ s₁.1 ≤ s₂.1 then 1 else 0
  | .arm _ _, .top => 1 | .arm _ _, .zero => 0
  | .top, .zero => 0 | .top, .arm _ _ => 0 | .top, .top => 1

/-- Arm-to-arm evaluation of `cartanEntryNat`. -/
theorem cartanEntryNat_arm_arm {t : ℕ} (p : Fin t → ℕ) (i j : Fin t)
    (s₁ : Fin (p i - 1)) (s₂ : Fin (p j - 1)) :
    cartanEntryNat p (.arm i s₁) (.arm j s₂) = if i = j ∧ s₁.1 ≤ s₂.1 then 1 else 0 := rfl

/-- Identification of `cartanEntryNat p u v` with `(canonicalCartanMatrix p u v).toNat`. -/
theorem cartanEntryNat_eq_toNat {t : ℕ} (p : Fin t → ℕ) (u v : CanonicalIndex p) :
    cartanEntryNat p u v = (canonicalCartanMatrix p u v).toNat := by
  cases u <;> cases v <;> simp [cartanEntryNat, canonicalCartanMatrix_apply]; split_ifs <;> rfl

private noncomputable def emptySubBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) {u v : CanonicalIndex p} (huv : ¬ u ≤ v) (h0 : cartanEntryNat p u v = 0) :
    Module.Basis (Fin (cartanEntryNat p u v)) k
      (piece p lam (v.toStringGroup - u.toStringGroup)) :=
  have hbot := piece_sub_eq_bot_of_not_le (p := p) lam
    (mt (CanonicalIndex.toStringGroup_le_iff hp).mp huv)
  have : Subsingleton (piece p lam (v.toStringGroup - u.toStringGroup)) :=
    ⟨fun x y ↦ Subtype.ext (((Submodule.mem_bot k).mp (hbot ▸ x.2)).trans
      ((Submodule.mem_bot k).mp (hbot ▸ y.2)).symm)⟩
  (Module.Basis.empty (ι := Fin 0) _).reindex (finCongr h0.symm)

/-- Explicit $k$-basis of `piece p lam (v.toStringGroup - u.toStringGroup)` for `0 < p i`. -/
noncomputable def pieceSubBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    ∀ (u v : CanonicalIndex p),
      Module.Basis (Fin (cartanEntryNat p u v)) k
        (piece p lam (v.toStringGroup - u.toStringGroup))
  | .zero, .zero | .top, .top =>
      (pieceZeroBasis hp lam).map (LinearEquiv.ofEq _ _ (congrArg (piece p lam) (sub_self _).symm))
  | .zero, .top => (pieceCanonicalBasis hp lam).map (LinearEquiv.ofEq _ _ (by simp))
  | .zero, .arm i s =>
      (pieceNsmulGenBasis hp lam (i := i) (s := s.1 + 1) (by have := s.isLt; omega)).map
        (LinearEquiv.ofEq _ _ (by simp))
  | .arm i s, .top =>
      (pieceNsmulGenBasis hp lam (i := i) (s := p i - (s.1 + 1)) (by have := hp i; omega)).map
        (LinearEquiv.ofEq _ _ (congrArg (piece p lam) (by
          rw [CanonicalIndex.toStringGroup_top, CanonicalIndex.toStringGroup_arm, ← nsmul_gen p i]
          exact eq_sub_of_add_eq (by
            rw [← add_nsmul, Nat.sub_add_cancel (by have := s.isLt; omega)]))))
  | .arm i s₁, .arm j s₂ =>
      if h : i = j ∧ s₁.1 ≤ s₂.1 then
        ((pieceNsmulGenBasis hp lam (i := i) (s := s₂.1 - s₁.1)
          (by have := s₂.isLt; have hji := congrArg p h.1.symm; omega)).map
          (LinearEquiv.ofEq _ _ (congrArg (piece p lam) (by
            rcases h with ⟨rfl, hle⟩; simp only [CanonicalIndex.toStringGroup_arm]
            exact eq_sub_of_add_eq (by rw [← add_nsmul]; congr 1; omega))))).reindex
          (finCongr (by simp [cartanEntryNat, h]))
      else emptySubBasis hp lam (by simpa using h) (by simp [cartanEntryNat, h])
  | .arm _ _, .zero | .top, .zero | .top, .arm _ _ => emptySubBasis hp lam (by simp) rfl

/-- Underlying coordinate value of the basis vector in `pieceSubBasis` at `(.zero, .zero)`. -/
theorem coe_pieceSubBasis_zero_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (r : Fin (cartanEntryNat p .zero .zero)) :
    (pieceSubBasis hp lam .zero .zero r : WeightedCoordAlg p lam) = 1 := by
  fin_cases r; simp [pieceSubBasis]

/-- Underlying coordinate value of the basis vector in `pieceSubBasis` at `(.top, .top)`. -/
theorem coe_pieceSubBasis_top_top {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (r : Fin (cartanEntryNat p .top .top)) :
    (pieceSubBasis hp lam .top .top r : WeightedCoordAlg p lam) = 1 := by
  fin_cases r; simp [pieceSubBasis]

/-- Underlying coordinate values of the two basis vectors in `pieceSubBasis` at `(.zero, .top)`. -/
theorem coe_pieceSubBasis_zero_top {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (r : Fin (cartanEntryNat p .zero .top)) :
    (pieceSubBasis hp lam .zero .top r : WeightedCoordAlg p lam) =
      if r.1 = 0 then gen p lam 1 ^ p 1 else gen p lam 0 ^ p 0 := by
  fin_cases r <;> simp [pieceSubBasis]

/-- Underlying coordinate value of the basis vector in `pieceSubBasis` at `(.zero, .arm i s)`. -/
theorem coe_pieceSubBasis_zero_arm {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (i : Fin (n + 2)) (s : Fin (p i - 1))
    (r : Fin (cartanEntryNat p .zero (.arm i s))) :
    (pieceSubBasis hp lam .zero (.arm i s) r : WeightedCoordAlg p lam) =
      gen p lam i ^ (s.1 + 1) := by
  fin_cases r; simp [pieceSubBasis]

/-- Underlying coordinate value of the basis vector in `pieceSubBasis` at `(.arm i s, .top)`. -/
theorem coe_pieceSubBasis_arm_top {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (i : Fin (n + 2)) (s : Fin (p i - 1))
    (r : Fin (cartanEntryNat p (.arm i s) .top)) :
    (pieceSubBasis hp lam (.arm i s) .top r : WeightedCoordAlg p lam) =
      gen p lam i ^ (p i - (s.1 + 1)) := by
  fin_cases r; simp [pieceSubBasis]

/-- Underlying coordinate value of the basis vector in `pieceSubBasis` along the same arm. -/
theorem coe_pieceSubBasis_arm_arm {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (i : Fin (n + 2)) {s₁ s₂ : Fin (p i - 1)} (hle : s₁.1 ≤ s₂.1)
    (r : Fin (cartanEntryNat p (.arm i s₁) (.arm i s₂))) :
    (pieceSubBasis hp lam (.arm i s₁) (.arm i s₂) r : WeightedCoordAlg p lam) =
      gen p lam i ^ (s₂.1 - s₁.1) := by
  have hr : r = ⟨0, by simp [cartanEntryNat, hle]⟩ :=
    Fin.ext (by have := r.isLt; simp [cartanEntryNat, hle] at this; omega)
  subst hr
  simp [pieceSubBasis, hle]

/-- **Hom-rank Cartan bridge** for coordinate pieces over `[Nontrivial k]` (`0 < p i`). -/
theorem finrank_piece_sub_eq_canonicalCartanMatrix {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    [Nontrivial k] (lam : Fin n → k) (u v : CanonicalIndex p) :
    (Module.finrank k (piece p lam (v.toStringGroup - u.toStringGroup)) : ℤ) =
      canonicalCartanMatrix p u v := by
  let _ := commRing_strongRankCondition k
  rw [Module.finrank_eq_card_basis (pieceSubBasis hp lam u v), Fintype.card_fin,
    cartanEntryNat_eq_toNat]
  exact Int.toNat_of_nonneg (by rw [canonicalCartanMatrix_apply]; split_ifs <;> omega)

/-- **Shifted line-bundle Hom-rank Cartan bridge** over `[Nontrivial k]` (`0 < p i`). -/
theorem finrank_lineHom_eq_canonicalCartanMatrix {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    [Nontrivial k] (lam : Fin n → k) (u v : CanonicalIndex p) :
    (Module.finrank k (lineObj p lam u.toStringGroup ⟶ lineObj p lam v.toStringGroup) : ℤ) =
      canonicalCartanMatrix p u v := by
  rw [(lineHomLinearEquiv p lam u.toStringGroup v.toStringGroup).finrank_eq]
  exact finrank_piece_sub_eq_canonicalCartanMatrix hp lam u v

end CanonicalEndAlg

end WeightedCoordAlg

end AlgebraicGeometry
