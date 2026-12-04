module

public import PaperLib.AlgebraicGeometry.Modules.Connection.Chart
public import PaperLib.AlgebraicGeometry.Modules.Oper.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Scheme-Chart $\mathrm{SL}_n$-Opers and Global $\mathbb{A}^1_K$ Realization

Building on the algebraic $\mathrm{SL}_n$-opers of
`PaperLib.AlgebraicGeometry.Modules.Oper.Basic` and the open-chart derivation framework of
`PaperLib.AlgebraicGeometry.Modules.Connection.Chart`, this module defines scheme-chart
Beilinson–Drinfeld $\mathrm{SL}_n$-opers `ChartSLOper` on `M : X.Modules` over open charts
$U \subseteq f^{-1}(V)$ of a scheme morphism $f : X \to S$, frame transport
`ChartSLOper.ofFrameEquiv`, the global section trivialization `freeSpecTopEquiv` of
`SheafOfModules.free` on affine schemes, the relative tangent derivation `affineLinePartialD`, and
the global rank-$n$ $\mathrm{SL}_n$-oper `affineLineChartSLOper` on
$\mathbb{A}^1_K \to \mathrm{Spec}\,K$ along $\partial_T$.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.ChartSLOper`,
  `AlgebraicGeometry.Scheme.Modules.ChartSLOper.ofFrameEquiv`.
* `AlgebraicGeometry.Scheme.Modules.freeSpecTopEquiv`,
  `AlgebraicGeometry.Scheme.Modules.affineLine_top_le`,
  `AlgebraicGeometry.Scheme.Modules.affineLinePartialD`,
  `AlgebraicGeometry.Scheme.Modules.affineLinePartialD_coord`,
  `AlgebraicGeometry.Scheme.Modules.affineLinePartialD_ne_zero`,
  `AlgebraicGeometry.Scheme.Modules.affineLineChartSLOper`,
  `AlgebraicGeometry.Scheme.Modules.exists_section_affineLineChartSLOper_connection_ne_zero`.
-/

public section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry

universe u

/-- A scheme-chart Beilinson–Drinfeld $\mathrm{SL}_n$-oper on `M : X.Modules` over an open chart
$U \subseteq f^{-1}(V)$ of `f : X ⟶ S` along `d : ChartDerivation f V U hUV`. -/
@[expose]
def ChartSLOper {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (d : ChartDerivation f V U hUV) (n : ℕ) : Type u :=
  @SLOper Γ(S, V) Γ(X, U) _ _ (chartAlgebra f V U hUV) d n Γ(M, U) _
    (chartBaseModule f V U hUV M) _ (chartScalarTower f V U hUV M)

/-- Construct a rank-$n$ `ChartSLOper` on `M : X.Modules` over $(U, V)$ from any
$\Gamma(X, U)$-linear trivialization $(\mathrm{Fin}\,n \to \Gamma(X, U)) \simeq_{\Gamma(X, U)}
\Gamma(M, U)$ by transporting `standardSLOper`. -/
@[expose]
noncomputable def ChartSLOper.ofFrameEquiv {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)
    (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V) (d : ChartDerivation f V U hUV) (n : ℕ)
    (e : (Fin n → Γ(X, U)) ≃ₗ[Γ(X, U)] Γ(M, U)) : ChartSLOper M f V U hUV d n :=
  let _ : Algebra Γ(S, V) Γ(X, U) := chartAlgebra f V U hUV
  let _ : Module Γ(S, V) Γ(M, U) := chartBaseModule f V U hUV M
  let _ : IsScalarTower Γ(S, V) Γ(X, U) Γ(M, U) := chartScalarTower f V U hUV M
  (standardSLOper d n).ofLinearEquiv e

/-- Canonical $\Gamma(\mathrm{Spec}\,A, \top)$-linear isomorphism between $n$-tuples of global
functions and global sections of `(FiniteLocallyFreeSheaf.free (Spec A) (ULift (Fin n))).obj`
(definitionally `SheafOfModules.free (R := (Spec A).ringCatSheaf) (ULift (Fin n))`). -/
noncomputable def freeSpecTopEquiv (A : CommRingCat.{u}) (n : ℕ) :
    (Fin n → Γ(Spec A, ⊤)) ≃ₗ[Γ(Spec A, ⊤)]
      Γ((FiniteLocallyFreeSheaf.free (Spec A) (ULift.{u} (Fin n))).obj, ⊤) := by
  let Mfree : (Spec A).Modules := (FiniteLocallyFreeSheaf.free (Spec A) (ULift.{u} (Fin n))).obj
  let eA : A ≃+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let isoObj := (TopCat.Sheaf.forget (ModuleCat A) (Spec A)).mapIso
    ((modulesSpecToSheaf (R := A)).mapIso (tildeFinsupp (R := A) (ULift.{u} (Fin n))))
  let e1 : (Fin n → A) ≃ₗ[A] Γ(Mfree, ⊤) :=
    (Finsupp.linearEquivFunOnFinite A A (Fin n)).symm.trans
      ((Finsupp.domLCongr (R := A) (M := A) Equiv.ulift.symm).trans
        ((tilde.isoTop (R := A) (ModuleCat.of A (ULift.{u} (Fin n) →₀ A))).toLinearEquiv.trans
          (isoObj.app (Opposite.op (⊤ : (Spec A).Opens))).toLinearEquiv))
  exact
    { toFun := fun v ↦ e1 (fun i ↦ eA.symm (v i))
      map_add' := fun u v ↦ by
        rw [show (fun i ↦ eA.symm ((u + v) i)) =
            (fun i ↦ eA.symm (u i)) + (fun i ↦ eA.symm (v i)) from
          funext fun i ↦ map_add eA.symm (u i) (v i), map_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        rw [show (fun i ↦ eA.symm ((r • v) i)) = eA.symm r • (fun i ↦ eA.symm (v i)) from
            funext fun i ↦ map_mul eA.symm r (v i),
          e1.map_smul, Scheme.Modules.smul_Spec_def]
        have hid : (Spec A).presheaf.map (⊤ : (Spec A).Opens).leTop.op = 𝟙 _ :=
          (Spec A).presheaf.map_id (op ⊤)
        have hinv : (Scheme.ΓSpecIso A).inv (eA.symm r) = r :=
          (Scheme.ΓSpecIso A).hom_inv_id_apply r
        rw [hinv, hid]; rfl
      invFun := fun m i ↦ eA (e1.symm m i)
      left_inv := fun v ↦ funext fun i ↦ by simp [eA]
      right_inv := fun m ↦
        (congrArg e1 (funext fun _ ↦ eA.symm_apply_apply _)).trans (e1.apply_symm_apply m) }

/-- Inclusion of $\top \subseteq \mathbb{A}^1_K$ into `(Spec.algebraMap K (Polynomial K)) ⁻¹ᵁ ⊤`. -/
lemma affineLine_top_le (K : Type u) [CommRing K] :
    (⊤ : (Spec (.of (Polynomial K))).Opens) ≤ (Spec.algebraMap K (Polynomial K)) ⁻¹ᵁ ⊤ := le_top

/-- Canonical relative tangent derivation $\partial_T$ on $\mathbb{A}^1_K \to \mathrm{Spec}\,K$. -/
noncomputable def affineLinePartialD (K : Type u) [CommRing K] :
    ChartDerivation (Spec.algebraMap K (Polynomial K)) ⊤ ⊤ (affineLine_top_le K) :=
  let f := Spec.algebraMap K (Polynomial K)
  let hle := affineLine_top_le K
  let _ : Algebra Γ(Spec (.of K), ⊤) Γ(Spec (.of (Polynomial K)), ⊤) := chartAlgebra f ⊤ ⊤ hle
  let eX : Polynomial K ≃+* Γ(Spec (.of (Polynomial K)), ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).symm.commRingCatIsoToRingEquiv
  Derivation.mk'
    { toFun := fun s ↦ eX (Polynomial.derivative (eX.symm s))
      map_add' := fun s₁ s₂ ↦ by rw [eX.symm.map_add, map_add, eX.map_add]
      map_smul' := fun c s ↦ by
        simp only [RingHom.id_apply]
        have hsmul : ∀ t : Γ(Spec (.of (Polynomial K)), ⊤), c • t = f.appLE ⊤ ⊤ hle c * t :=
          fun _ ↦ rfl
        have hc : eX.symm (f.appLE ⊤ ⊤ hle c) =
            Polynomial.C ((Scheme.ΓSpecIso (.of K)).hom c) := by
          rw [show f.appLE ⊤ ⊤ hle = f.appTop by rw [Scheme.Hom.appLE]; exact Category.comp_id _]
          exact (ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (Polynomial K)))) c).trans
            (Polynomial.algebraMap_apply _)
        rw [hsmul s, hsmul (eX _), eX.symm.map_mul, hc, Polynomial.derivative_C_mul, eX.map_mul,
          ← hc, eX.apply_symm_apply] }
    (fun s₁ s₂ ↦ by
      change eX (Polynomial.derivative (eX.symm (s₁ * s₂))) =
        s₁ * eX (Polynomial.derivative (eX.symm s₂)) +
          s₂ * eX (Polynomial.derivative (eX.symm s₁))
      rw [eX.symm.map_mul, Polynomial.derivative_mul, eX.map_add, eX.map_mul, eX.map_mul,
        eX.apply_symm_apply, eX.apply_symm_apply]; ring)

/-- Evaluating $\partial_T$ on $T \in \Gamma(\mathbb{A}^1_K, \top)$ yields $1$. -/
@[simp, grind =]
theorem affineLinePartialD_coord (K : Type u) [CommRing K] :
    affineLinePartialD K (affineLineCoord K) = 1 := by
  change (Scheme.ΓSpecIso (.of (Polynomial K))).symm.commRingCatIsoToRingEquiv
    (Polynomial.derivative ((Scheme.ΓSpecIso (.of (Polynomial K))).hom
      ((Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X))) = 1
  rw [Iso.inv_hom_id_apply, Polynomial.derivative_X, map_one]

/-- Over any nontrivial commutative ring $K$, $\partial_T$ on $\mathbb{A}^1_K \to \mathrm{Spec}\,K$
is nonzero. -/
theorem affineLinePartialD_ne_zero (K : Type u) [CommRing K] [Nontrivial K] :
    affineLinePartialD K ≠ 0 := by
  have : Nontrivial Γ(Spec (.of (Polynomial K)), ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  intro h; have h1 := affineLinePartialD_coord K
  rw [h, zero_apply_chartDerivation] at h1; exact zero_ne_one h1

/-- Canonical global rank-$n$ Beilinson–Drinfeld $\mathrm{SL}_n$-oper on the free module sheaf
`(FiniteLocallyFreeSheaf.free (Spec (.of (Polynomial K))) (ULift (Fin n))).obj` (definitionally
`SheafOfModules.free (R := (Spec (.of (Polynomial K))).ringCatSheaf) (ULift (Fin n))`) over
$\mathbb{A}^1_K = \mathrm{Spec}\,K[T] \to \mathrm{Spec}\,K$ along $\partial_T$. -/
@[expose]
noncomputable def affineLineChartSLOper (K : Type u) [CommRing K] (n : ℕ) :
    ChartSLOper
      (M := SheafOfModules.free (R := (Spec (.of (Polynomial K))).ringCatSheaf) (ULift.{u} (Fin n)))
      (Spec.algebraMap K (Polynomial K)) ⊤ ⊤ (affineLine_top_le K)
      (affineLinePartialD K) n :=
  ChartSLOper.ofFrameEquiv
    (FiniteLocallyFreeSheaf.free (Spec (.of (Polynomial K))) (ULift.{u} (Fin n))).obj
    (Spec.algebraMap K (Polynomial K)) ⊤ ⊤ (affineLine_top_le K)
    (affineLinePartialD K) n (freeSpecTopEquiv (.of (Polynomial K)) n)

/-- Over any nontrivial commutative ring $K$ and rank $n \ge 2$, `affineLineChartSLOper K n` acts
nontrivially on global sections of $\mathcal{O}_{\mathbb{A}^1_K}^{\oplus n}$. -/
theorem exists_section_affineLineChartSLOper_connection_ne_zero (K : Type u) [CommRing K]
    [Nontrivial K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Γ((FiniteLocallyFreeSheaf.free (Spec (.of (Polynomial K))) (ULift.{u} (Fin n))).obj, ⊤),
      (@SLOper.connection _ _ _ _
        (chartAlgebra (Spec.algebraMap K (Polynomial K)) ⊤ ⊤ (affineLine_top_le K))
        (affineLinePartialD K) n _ _
        (chartBaseModule (Spec.algebraMap K (Polynomial K)) ⊤ ⊤ (affineLine_top_le K)
          (FiniteLocallyFreeSheaf.free (Spec (.of (Polynomial K))) (ULift.{u} (Fin n))).obj) _
        (chartScalarTower (Spec.algebraMap K (Polynomial K)) ⊤ ⊤ (affineLine_top_le K)
          (FiniteLocallyFreeSheaf.free (Spec (.of (Polynomial K))) (ULift.{u} (Fin n))).obj)
        (affineLineChartSLOper K n)) s ≠ 0 := by
  let f := Spec.algebraMap K (Polynomial K)
  let hle := affineLine_top_le K
  let Mfree := (FiniteLocallyFreeSheaf.free (Spec (.of (Polynomial K))) (ULift.{u} (Fin n))).obj
  let _ : Algebra Γ(Spec (.of K), ⊤) Γ(Spec (.of (Polynomial K)), ⊤) := chartAlgebra f ⊤ ⊤ hle
  let _ : Module Γ(Spec (.of K), ⊤) Γ(Mfree, ⊤) := chartBaseModule f ⊤ ⊤ hle Mfree
  let _ : IsScalarTower Γ(Spec (.of K), ⊤) Γ(Spec (.of (Polynomial K)), ⊤) Γ(Mfree, ⊤) :=
    chartScalarTower f ⊤ ⊤ hle Mfree
  have : Nontrivial Γ(Spec (.of (Polynomial K)), ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial K))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  let op : SLOper Γ(Spec (.of K), ⊤) Γ(Spec (.of (Polynomial K)), ⊤) (affineLinePartialD K) n
      Γ(Mfree, ⊤) := affineLineChartSLOper K n
  let v : Fin n → Γ(Spec (.of (Polynomial K)), ⊤) := fun i ↦ if i.1 = 0 then 1 else 0
  refine ⟨freeSpecTopEquiv (.of (Polynomial K)) n v, fun hv ↦ ?_⟩
  rw [show op.connection (freeSpecTopEquiv (.of (Polynomial K)) n v) =
      freeSpecTopEquiv (.of (Polynomial K)) n (localGaugeConnection (affineLinePartialD K)
        (PaperLib.Matrix.principalNilpotentSubdiag Γ(Spec (.of (Polynomial K)), ⊤) n) v) from
    op.connection_frame v] at hv
  have hvec := (freeSpecTopEquiv (.of (Polynomial K)) n).injective
    (hv.trans (map_zero (freeSpecTopEquiv (.of (Polynomial K)) n)).symm)
  have h1 : (affineLinePartialD K : Γ(Spec (.of (Polynomial K)), ⊤) →
      Γ(Spec (.of (Polynomial K)), ⊤)) (v ⟨1, hn⟩) +
      (PaperLib.Matrix.principalNilpotentSubdiag Γ(Spec (.of (Polynomial K)), ⊤) n).mulVec v
        ⟨1, hn⟩ = 0 :=
    congr_fun hvec ⟨1, hn⟩
  have hd0 : (affineLinePartialD K : Γ(Spec (.of (Polynomial K)), ⊤) →
      Γ(Spec (.of (Polynomial K)), ⊤)) 0 = 0 :=
    @Derivation.map_zero _ _ _ _ _ _ (chartAlgebra f ⊤ ⊤ hle) _
      (@Algebra.toModule _ _ _ _ (chartAlgebra f ⊤ ⊤ hle)) (affineLinePartialD K)
  rw [show v ⟨1, hn⟩ = 0 by simp [v], hd0, zero_add,
    PaperLib.Matrix.mulVec_principalNilpotentSubdiag] at h1
  simp [v] at h1

end AlgebraicGeometry.Scheme.Modules
