module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusModel

/-!
# Linear Path Bundles of Noncommutative Tori

Constructs the continuous linear path bundle `TorusPathBundle n θ` along $t \mapsto t\theta$
over $[0, 1]$ with fiber `TorusModel n (t • θ)` at $t \in [0, 1]$, proves via Pimsner–Voiculescu
five-lemma induction that every fiber evaluation induces isomorphisms on $K_0$ and $K_1$, and
proves density of $C([0, 1], \mathbb{C})$-valued trigonometric polynomials in
`TorusPathBundle n θ`.

## Main declarations

- **Path bundle construction & structure**: `CStarAlgebra.TorusPathHilbert`,
  `CStarAlgebra.TorusPathPack`, `CStarAlgebra.TorusPathBundle`,
  `CStarAlgebra.torusPathCenterIncl`, `CStarAlgebra.torusPathGen`,
  `CStarAlgebra.torusPathGauge`, `CStarAlgebra.torusPathEval`.
- **Fiber $K$-theory rigidity (ELPW)**: `CStarAlgebra.torusPathEval_k0_bijective`,
  `CStarAlgebra.torusPathEval_k1_bijective`.
- **Monomials & polynomial density**: `CStarAlgebra.torusPathStepIncl`,
  `CStarAlgebra.torusPathStepPoly`, `CStarAlgebra.torusPathMonomial`,
  `CStarAlgebra.torusPathEval_monomial`, `CStarAlgebra.torusPathPoly_dense`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 4: Linear Path Bundle `TorusPathBundle n θ` and Fiber $K$-Theory Rigidity -/

section TorusPathBundleSection

/-- Pointwise evaluation $f \mapsto f(t)$ on $C([0, 1], \mathbb{C})$ as a $*$-homomorphism. -/
def pathEvalC (t : unitInterval) : C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Evaluation at any $t_0 \in [0, 1]$ on $C([0, 1], \mathbb{C})$ is a unital homotopy
equivalence. -/
lemma isUnitalHomotopyEquiv_pathEvalC (t₀ : unitInterval) :
    IsUnitalHomotopyEquiv (pathEvalC t₀) := by
  let g : ℂ →⋆ₐ[ℂ] C(unitInterval, ℂ) :=
    { toFun := fun c ↦ ContinuousMap.const unitInterval c
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let mix : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨(1 - (p.1 : ℝ)) * (t₀ : ℝ) + (p.1 : ℝ) * (p.2 : ℝ),
      ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) t₀.2.1) (mul_nonneg p.1.2.1 p.2.2.1), by
        have h1 : (1 - (p.1 : ℝ)) * (t₀ : ℝ) ≤ (1 - (p.1 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left t₀.2.2 (sub_nonneg.mpr p.1.2.2)
        have h2 : (p.1 : ℝ) * (p.2 : ℝ) ≤ (p.1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left p.2.2.2 p.1.2.1
        linarith⟩⟩
  have hmix_cont : Continuous mix :=
    Continuous.subtype_mk
      (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))) _
  let H (u : unitInterval) : C(unitInterval, ℂ) →⋆ₐ[ℂ] C(unitInterval, ℂ) :=
    { toFun := fun h ↦ ⟨fun s ↦ h (mix (u, s)),
        h.continuous.comp (hmix_cont.comp (continuous_const.prodMk continuous_id))⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hH_cont (h : C(unitInterval, ℂ)) : Continuous fun u ↦ H u h := by
    let F : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun p ↦ h (mix p), h.continuous.comp hmix_cont⟩
    exact (ContinuousMap.curry F).continuous
  refine ⟨g, ?_, ?_⟩
  · refine ⟨H, hH_cont, ?_, ?_⟩
    · ext h s
      change h ⟨(1 - (0 : ℝ)) * (t₀ : ℝ) + (0 : ℝ) * (s : ℝ), _⟩ = h t₀
      congr 1; apply Subtype.ext; simp
    · ext h s
      change h ⟨(1 - (1 : ℝ)) * (t₀ : ℝ) + (1 : ℝ) * (s : ℝ), _⟩ = h s
      congr 1; apply Subtype.ext; simp
  · have hcomp : (pathEvalC t₀).comp g = StarAlgHom.id ℂ ℂ := by ext c; rfl
    rw [hcomp]; exact .refl _

/-- Central continuous unitary $t \mapsto \exp(2\pi i t r)$ in $C([0, 1], \mathbb{C})$. -/
noncomputable def pathPhase (r : ℝ) : unitary C(unitInterval, ℂ) :=
  ⟨⟨fun t ↦ torusPhase ((t : ℝ) * r),
      continuous_torusPhase.comp (continuous_subtype_val.mul continuous_const)⟩,
    by ext t; exact star_mul_torusPhase _,
    by ext t; exact torusPhase_mul_star _⟩

/-- Pointwise evaluation of `pathPhase r` at $t \in [0, 1]$. -/
@[simp] lemma pathPhase_apply (r : ℝ) (t : unitInterval) :
    (pathPhase r : C(unitInterval, ℂ)) t = torusPhase ((t : ℝ) * r) := rfl

/-- The path phase at parameter $0$ is the constant unit function $1$. -/
lemma pathPhase_zero : (pathPhase 0 : C(unitInterval, ℂ)) = 1 := by
  ext t; simp

/-- Additivity of the parameter in `pathPhase`. -/
lemma pathPhase_add (r s : ℝ) :
    (pathPhase (r + s) : C(unitInterval, ℂ)) =
      (pathPhase r : C(unitInterval, ℂ)) * (pathPhase s : C(unitInterval, ℂ)) := by
  ext t; simp only [ContinuousMap.mul_apply, pathPhase_apply, mul_add, torusPhase_add]

/-- Recursive Hilbert-space bundle for `TorusPathBundle n θ`. -/
noncomputable abbrev torusPathHilbertPack (n : ℕ) : TorusHilbertPack :=
  Nat.rec
    ⟨UniversalGNSSpace C(unitInterval, ℂ), inferInstance, inferInstance, inferInstance⟩
    (fun _ prev ↦
      let _ := prev.instNorm
      let _ := prev.instInner
      let _ := prev.instComplete
      ⟨HilbertZ prev.carrier, inferInstance, inferInstance, inferInstance⟩)
    n

/-- Recursive Hilbert space for `TorusPathBundle n θ`. -/
abbrev TorusPathHilbert (n : ℕ) : Type :=
  (torusPathHilbertPack n).carrier

/-- Canonical `NormedAddCommGroup` instance on `TorusPathHilbert n`. -/
noncomputable instance instNormedAddCommGroupTorusPathHilbert (n : ℕ) :
    NormedAddCommGroup (TorusPathHilbert n) :=
  (torusPathHilbertPack n).instNorm

/-- Canonical complex `InnerProductSpace` instance on `TorusPathHilbert n`. -/
noncomputable instance instInnerProductSpaceTorusPathHilbert (n : ℕ) :
    InnerProductSpace ℂ (TorusPathHilbert n) :=
  (torusPathHilbertPack n).instInner

/-- Canonical `CompleteSpace` instance on `TorusPathHilbert n`. -/
noncomputable instance instCompleteSpaceTorusPathHilbert (n : ℕ) :
    CompleteSpace (TorusPathHilbert n) :=
  (torusPathHilbertPack n).instComplete

/-- Bundled recursive data for the linear path bundle `TorusPathBundle n θ` over $[0, 1]$ with
fibers `TorusModel n (t • θ)`. -/
structure TorusPathPack (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) : Type 1 where
  /-- Carrier type of the path bundle. -/
  carrier : Type
  /-- C*-algebra structure on `carrier`. -/
  instCStar : CStarAlgebra carrier
  /-- Partial order on `carrier`. -/
  instOrder : PartialOrder carrier
  /-- Star-ordered ring structure on `carrier`. -/
  instStarOrder : StarOrderedRing carrier
  /-- Faithful representation on `TorusPathHilbert n`. -/
  rep : carrier →⋆ₐ[ℂ] (TorusPathHilbert n →L[ℂ] TorusPathHilbert n)
  /-- Faithfulness (injectivity) of `rep`. -/
  rep_inj : Function.Injective rep
  /-- Central inclusion of `C([0, 1], ℂ)`. -/
  centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] carrier
  /-- Centrality of the image of `centerIncl`. -/
  center_comm : ∀ f x, centerIncl f * x = x * centerIncl f
  /-- Global generating unitaries. -/
  gen : Fin n → unitary carrier
  /-- Gauge automorphism action on `carrier`. -/
  pathGauge : (Fin n → ℝ) → (carrier ≃⋆ₐ[ℂ] carrier)
  /-- The gauge automorphism at parameter $0$ is the identity. -/
  pathGauge_zero : ∀ x, pathGauge 0 x = x
  /-- Additivity of the gauge action in its parameter. -/
  pathGauge_add : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x)
  /-- The gauge action fixes the central subalgebra $C([0, 1], \mathbb{C})$ pointwise. -/
  pathGauge_center : ∀ r f, pathGauge r (centerIncl f) = centerIncl f
  /-- Action of `pathGauge` on the generating unitaries via `pathPhase`. -/
  pathGauge_gen : ∀ r j,
    pathGauge r (gen j : carrier) =
      centerIncl (pathPhase (r j) : C(unitInterval, ℂ)) * (gen j : carrier)
  /-- Fiber evaluation at `t ∈ [0, 1]`. -/
  eval : ∀ t : unitInterval, carrier →⋆ₐ[ℂ] TorusModel n ((t : ℝ) • θ)
  /-- Compatibility of fiber evaluation with the central inclusion of $C([0, 1], \mathbb{C})$. -/
  eval_center : ∀ t f, eval t (centerIncl f) = f t • (1 : TorusModel n ((t : ℝ) • θ))
  /-- Fiber evaluation sends each global unitary generator to the fiber generator. -/
  eval_gen : ∀ t j,
    eval t (gen j : carrier) = (torusGen n ((t : ℝ) • θ) j : TorusModel n ((t : ℝ) • θ))
  /-- Equivariance of fiber evaluation with respect to the gauge actions. -/
  eval_pathGauge : ∀ t r x,
    eval t (pathGauge r x) = torusGauge n ((t : ℝ) • θ) ((t : ℝ) • r) (eval t x)
  /-- Bijectivity of the induced map on $K_0$ for every fiber evaluation. -/
  eval_k0_bij : ∀ t, Function.Bijective (StarProjection.OrderedK0.map (eval t))
  /-- Bijectivity of the induced map on $K_1$ for every fiber evaluation. -/
  eval_k1_bij : ∀ t, Function.Bijective (K1Group.map (eval t))

/-- Base-case `n = 0` path bundle package with carrier `C([0, 1], ℂ)`. -/
noncomputable def torusPathPackZero (θ : Matrix (Fin 0) (Fin 0) ℝ) :
    TorusPathPack 0 θ where
  carrier := C(unitInterval, ℂ)
  instCStar := inferInstance
  instOrder := inferInstance
  instStarOrder := inferInstance
  rep := unitalGelfandNaimarkRep C(unitInterval, ℂ)
  rep_inj := injective_unitalGelfandNaimarkRep C(unitInterval, ℂ)
  centerIncl := StarAlgHom.id ℂ C(unitInterval, ℂ)
  center_comm := fun f x ↦ mul_comm f x
  gen := Fin.elim0
  pathGauge := fun _ ↦ StarAlgEquiv.refl ℂ C(unitInterval, ℂ)
  pathGauge_zero := fun _ ↦ rfl
  pathGauge_add := fun _ _ _ ↦ rfl
  pathGauge_center := fun _ _ ↦ rfl
  pathGauge_gen := fun _ j ↦ j.elim0
  eval := fun t ↦ pathEvalC t
  eval_center := fun t f ↦ (mul_one (f t)).symm
  eval_gen := fun _ j ↦ j.elim0
  eval_pathGauge := fun _ _ _ ↦ rfl
  eval_k0_bij := fun t ↦ (isUnitalHomotopyEquiv_pathEvalC t).k0Map_bijective
  eval_k1_bij := fun t ↦ (isUnitalHomotopyEquiv_pathEvalC t).k1Map_bijective

/-- Centrality of the embedded $C([0, 1], \mathbb{C})$ subalgebra after one crossed-product
induction step. -/
lemma torusPathPackSucc_centerComm {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    (rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (f : C(unitInterval, ℂ))
    (x : CrossedProductZ rep (pathGauge (torusLastRow θ))) :
    ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp centerIncl) f * x =
      x * ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp centerIncl) f := by
  let α := pathGauge (torusLastRow θ)
  let B := CrossedProductZ rep α
  let cIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] B := (CrossedProductZ.incl rep α).comp centerIncl
  change cIncl f * x = x * cIncl f
  have hcl : IsClosed {y : B | cIncl f * y = y * cIncl f} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hshift : (CrossedProductZ.shift rep α : B) * cIncl f =
      cIncl f * (CrossedProductZ.shift rep α : B) := by
    change (CrossedProductZ.shift rep α : B) * CrossedProductZ.incl rep α (centerIncl f) = _
    rw [CrossedProductZ.shift_mul_incl, hpgc]; rfl
  have hzpow : ∀ k : ℤ,
      ((CrossedProductZ.shift rep α ^ k : unitary B) : B) * cIncl f =
        cIncl f * ((CrossedProductZ.shift rep α ^ k : unitary B) : B) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, Submonoid.coe_mul, mul_assoc, hshift, ← mul_assoc, ih, mul_assoc]
    | pred m ih =>
      rw [zpow_sub_one, Submonoid.coe_mul]
      have hinv : (((CrossedProductZ.shift rep α)⁻¹ : unitary B) : B) * cIncl f =
          cIncl f * (((CrossedProductZ.shift rep α)⁻¹ : unitary B) : B) := by
        let u : B := CrossedProductZ.shift rep α
        let ui : B := ((CrossedProductZ.shift rep α)⁻¹ : unitary B)
        have hu1 : u * ui = 1 := by
          change ((CrossedProductZ.shift rep α * (CrossedProductZ.shift rep α)⁻¹ :
            unitary B) : B) = 1
          rw [mul_inv_cancel]; rfl
        have hu2 : ui * u = 1 := by
          change (((CrossedProductZ.shift rep α)⁻¹ * CrossedProductZ.shift rep α :
            unitary B) : B) = 1
          rw [inv_mul_cancel]; rfl
        calc ui * cIncl f = ui * (cIncl f * (u * ui)) := by rw [hu1, mul_one]
          _ = ui * ((cIncl f * u) * ui) := by rw [mul_assoc]
          _ = ui * ((u * cIncl f) * ui) := by rw [hshift]
          _ = (ui * u) * (cIncl f * ui) := by simp only [mul_assoc]
          _ = cIncl f * ui := by rw [hu2, one_mul]
      rw [mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
  have hpoly : ∀ c : ℤ →₀ C,
      cIncl f * CrossedProductZ.poly rep α c =
        CrossedProductZ.poly rep α c * cIncl f := fun c ↦ by
    rw [CrossedProductZ.poly_eq_sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← hzpow k, mul_assoc, mul_assoc]
    congr 1
    change CrossedProductZ.incl rep α (centerIncl f) * CrossedProductZ.incl rep α (c k) =
      CrossedProductZ.incl rep α (c k) * CrossedProductZ.incl rep α (centerIncl f)
    rw [← map_mul, ← map_mul, hc_comm₀]
  exact closure_minimal (by rintro _ ⟨c, rfl⟩; exact hpoly c) hcl
    ((CrossedProductZ.dense_range_poly rep α).closure_eq.symm ▸ Set.mem_univ x)

/-- Covariance relation for lifting the gauge action across one crossed-product step of the
path bundle. -/
lemma torusPathPackSucc_cov {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    (rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)) (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1) → ℝ) (a : C) :
    ((Unitary.mapStarAlgHom
          ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp centerIncl)
          (pathPhase (r (Fin.last n))) *
        CrossedProductZ.shift rep (pathGauge (torusLastRow θ)) :
        unitary (CrossedProductZ rep (pathGauge (torusLastRow θ)))) :
        CrossedProductZ rep (pathGauge (torusLastRow θ))) *
      ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp
        (pathGauge (fun j ↦ r j.castSucc)).toStarAlgHom) a =
      ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp
        (pathGauge (fun j ↦ r j.castSucc)).toStarAlgHom)
        (pathGauge (torusLastRow θ) a) *
      ((Unitary.mapStarAlgHom
          ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp centerIncl)
          (pathPhase (r (Fin.last n))) *
        CrossedProductZ.shift rep (pathGauge (torusLastRow θ)) :
        unitary (CrossedProductZ rep (pathGauge (torusLastRow θ)))) :
        CrossedProductZ rep (pathGauge (torusLastRow θ))) := by
  let α := pathGauge (torusLastRow θ)
  let B := CrossedProductZ rep α
  let cIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] B := (CrossedProductZ.incl rep α).comp centerIncl
  change (cIncl (pathPhase (r (Fin.last n)) : C(unitInterval, ℂ)) *
      (CrossedProductZ.shift rep α : B)) *
      CrossedProductZ.incl rep α (pathGauge (fun j ↦ r j.castSucc) a) =
    CrossedProductZ.incl rep α (pathGauge (fun j ↦ r j.castSucc) (α a)) *
      (cIncl (pathPhase (r (Fin.last n)) : C(unitInterval, ℂ)) *
        (CrossedProductZ.shift rep α : B))
  rw [mul_assoc, CrossedProductZ.shift_mul_incl, ← mul_assoc,
    torusPathPackSucc_centerComm rep centerIncl hc_comm₀ pathGauge hpgc θ, mul_assoc]
  congr 2
  dsimp only [α]
  rw [← hpga, ← hpga, add_comm]

/-- Gauge endomorphism for the crossed-product induction step of the path bundle. -/
noncomputable def torusPathPackSuccGaugeHom {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1) → ℝ) :
    CrossedProductZ rep (pathGauge (torusLastRow θ)) →⋆ₐ[ℂ]
      CrossedProductZ rep (pathGauge (torusLastRow θ)) :=
  CrossedProductZ.lift hrep (pathGauge (torusLastRow θ))
    ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp
      (pathGauge (fun j ↦ r j.castSucc)).toStarAlgHom)
    (Unitary.mapStarAlgHom
        ((CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp centerIncl)
        (pathPhase (r (Fin.last n))) *
      CrossedProductZ.shift rep (pathGauge (torusLastRow θ)))
    (torusPathPackSucc_cov rep centerIncl hc_comm₀ pathGauge hpga hpgc θ r)

/-- The step gauge endomorphism at parameter $0$ is the identity homomorphism. -/
lemma torusPathPackSuccGaugeHom_zero {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hpg0 : ∀ x, pathGauge 0 x = x)
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ 0 =
      StarAlgHom.id ℂ _ :=
  CrossedProductZ.ext_of_generators rep (pathGauge (torusLastRow θ))
    (fun a ↦ by
      rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_incl]
      exact congrArg (CrossedProductZ.incl rep (pathGauge (torusLastRow θ))) (hpg0 a))
    (by
      rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_shift]
      change ((CrossedProductZ.incl rep _).comp centerIncl)
          (pathPhase (0 : ℝ) : C(unitInterval, ℂ)) * _ = _
      rw [pathPhase_zero, map_one, one_mul]; rfl)

/-- Composition of step gauge endomorphisms corresponds to addition of parameters. -/
lemma torusPathPackSuccGaugeHom_add {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r s : Fin (n + 1) → ℝ) :
    (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r).comp
        (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ s) =
      torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ (r + s) :=
  CrossedProductZ.ext_of_generators rep (pathGauge (torusLastRow θ))
    (fun a ↦ by
      change torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
          (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ s
            (CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) a)) = _
      simp only [torusPathPackSuccGaugeHom, CrossedProductZ.lift_incl, StarAlgHom.comp_apply]
      exact congrArg (CrossedProductZ.incl rep (pathGauge (torusLastRow θ))) (hpga _ _ a).symm)
    (by
      let α := pathGauge (torusLastRow θ)
      let B := CrossedProductZ rep α
      let cIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] B :=
        (CrossedProductZ.incl rep α).comp centerIncl
      change torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
          (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ s
            (CrossedProductZ.shift rep α : B)) = _
      have hsh : ∀ u : Fin (n + 1) → ℝ,
          torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ u
            (CrossedProductZ.shift rep α : B) =
            cIncl (pathPhase (u (Fin.last n)) : C(unitInterval, ℂ)) *
              (CrossedProductZ.shift rep α : B) := fun u ↦ by
        rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_shift]; rfl
      have hcen : ∀ u f,
          torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ u (cIncl f) =
            cIncl f := fun u f ↦ by
        change torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ u
          (CrossedProductZ.incl rep α (centerIncl f)) = _
        rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_incl]
        change CrossedProductZ.incl rep α (pathGauge _ (centerIncl f)) = _
        rw [hpgc]; rfl
      rw [hsh s, map_mul, hcen r, hsh r, hsh (r + s), ← mul_assoc, ← map_mul, ← pathPhase_add,
        add_comm, Pi.add_apply])

/-- Gauge automorphism for the crossed-product induction step of the path bundle. -/
noncomputable def torusPathPackSuccGauge {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hpg0 : ∀ x, pathGauge 0 x = x)
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (n + 1) → ℝ) :
    CrossedProductZ rep (pathGauge (torusLastRow θ)) ≃⋆ₐ[ℂ]
      CrossedProductZ rep (pathGauge (torusLastRow θ)) where
  toFun := torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
  invFun := torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ (-r)
  left_inv x := by
    have h := DFunLike.congr_fun
      (torusPathPackSuccGaugeHom_add hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ (-r) r) x
    rw [neg_add_cancel,
      torusPathPackSuccGaugeHom_zero hrep centerIncl hc_comm₀ pathGauge hpg0 hpga hpgc θ] at h
    exact h
  right_inv x := by
    have h := DFunLike.congr_fun
      (torusPathPackSuccGaugeHom_add hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r (-r)) x
    rw [add_neg_cancel,
      torusPathPackSuccGaugeHom_zero hrep centerIncl hc_comm₀ pathGauge hpg0 hpga hpgc θ] at h
    exact h
  map_mul' :=
    map_mul (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r)
  map_add' :=
    map_add (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r)
  map_smul' :=
    map_smul (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r)
  map_star' :=
    map_star (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r)

/-- Fiber evaluation homomorphism at `t` for the crossed-product induction step of the path
bundle. -/
noncomputable def torusPathPackSuccEval {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (eval : ∀ t : unitInterval, C →⋆ₐ[ℂ] TorusModel n (torusSubMat ((t : ℝ) • θ)))
    (heval_pg : ∀ t r x,
      eval t (pathGauge r x) =
        torusGauge n (torusSubMat ((t : ℝ) • θ)) ((t : ℝ) • r) (eval t x))
    (t : unitInterval) :
    CrossedProductZ rep (pathGauge (torusLastRow θ)) →⋆ₐ[ℂ]
      TorusModel (n + 1) ((t : ℝ) • θ) :=
  CrossedProductZ.map hrep (pathGauge (torusLastRow θ))
    (torusRep n (torusSubMat ((t : ℝ) • θ)))
    (torusGauge n (torusSubMat ((t : ℝ) • θ)) (torusLastRow ((t : ℝ) • θ)))
    (eval t) (fun a ↦ by rw [torusLastRow_smul]; exact heval_pg t (torusLastRow θ) a)

private lemma torusPathPackSuccEval_incl {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (eval : ∀ t : unitInterval, C →⋆ₐ[ℂ] TorusModel n (torusSubMat ((t : ℝ) • θ)))
    (heval_pg : ∀ t r x,
      eval t (pathGauge r x) =
        torusGauge n (torusSubMat ((t : ℝ) • θ)) ((t : ℝ) • r) (eval t x))
    (t : unitInterval) (a : C) :
    torusPathPackSuccEval hrep pathGauge θ eval heval_pg t
        (CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) a) =
      torusStepIncl ((t : ℝ) • θ) (eval t a) :=
  CrossedProductZ.map_incl hrep (pathGauge (torusLastRow θ))
    (torusRep n (torusSubMat ((t : ℝ) • θ)))
    (torusGauge n (torusSubMat ((t : ℝ) • θ)) (torusLastRow ((t : ℝ) • θ)))
    (eval t) (fun b ↦ by rw [torusLastRow_smul]; exact heval_pg t (torusLastRow θ) b) a

private lemma torusPathPackSuccEval_shift {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (eval : ∀ t : unitInterval, C →⋆ₐ[ℂ] TorusModel n (torusSubMat ((t : ℝ) • θ)))
    (heval_pg : ∀ t r x,
      eval t (pathGauge r x) =
        torusGauge n (torusSubMat ((t : ℝ) • θ)) ((t : ℝ) • r) (eval t x))
    (t : unitInterval) :
    torusPathPackSuccEval hrep pathGauge θ eval heval_pg t
        (CrossedProductZ.shift rep (pathGauge (torusLastRow θ)) :
          CrossedProductZ rep (pathGauge (torusLastRow θ))) =
      (torusGen (n + 1) ((t : ℝ) • θ) (Fin.last n) :
        TorusModel (n + 1) ((t : ℝ) • θ)) := by
  rw [torusGen_last]
  exact CrossedProductZ.map_shift hrep (pathGauge (torusLastRow θ))
    (torusRep n (torusSubMat ((t : ℝ) • θ)))
    (torusGauge n (torusSubMat ((t : ℝ) • θ)) (torusLastRow ((t : ℝ) • θ)))
    (eval t) (fun b ↦ by rw [torusLastRow_smul]; exact heval_pg t (torusLastRow θ) b)

/-- Equivariance of the inductive-step fiber evaluation with respect to the path and fiber
gauge actions. -/
lemma torusPathPackSucc_eval_pathGauge {n : ℕ} {H C : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra C]
    {rep : C →⋆ₐ[ℂ] (H →L[ℂ] H)} (hrep : Function.Injective rep)
    (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C)) (hpg0 : ∀ x, pathGauge 0 x = x)
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (eval : ∀ t : unitInterval, C →⋆ₐ[ℂ] TorusModel n (torusSubMat ((t : ℝ) • θ)))
    (heval_c : ∀ t f,
      eval t (centerIncl f) = f t • (1 : TorusModel n (torusSubMat ((t : ℝ) • θ))))
    (heval_pg : ∀ t r x,
      eval t (pathGauge r x) =
        torusGauge n (torusSubMat ((t : ℝ) • θ)) ((t : ℝ) • r) (eval t x))
    (t : unitInterval) (r : Fin (n + 1) → ℝ)
    (x : CrossedProductZ rep (pathGauge (torusLastRow θ))) :
    torusPathPackSuccEval hrep pathGauge θ eval heval_pg t
        (torusPathPackSuccGauge hrep centerIncl hc_comm₀ pathGauge hpg0 hpga hpgc θ r x) =
      torusGauge (n + 1) ((t : ℝ) • θ) ((t : ℝ) • r)
        (torusPathPackSuccEval hrep pathGauge θ eval heval_pg t x) := by
  let α := pathGauge (torusLastRow θ)
  let B := CrossedProductZ rep α
  let ev := torusPathPackSuccEval hrep pathGauge θ eval heval_pg t
  let g := torusPathPackSuccGauge hrep centerIncl hc_comm₀ pathGauge hpg0 hpga hpgc θ r
  have h : ev.comp g.toStarAlgHom =
      (torusGauge (n + 1) ((t : ℝ) • θ) ((t : ℝ) • r)).toStarAlgHom.comp ev :=
    CrossedProductZ.ext_of_generators rep α
      (fun a ↦ by
        change ev (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
            (CrossedProductZ.incl rep α a)) =
          torusGauge (n + 1) ((t : ℝ) • θ) ((t : ℝ) • r)
            (ev (CrossedProductZ.incl rep α a))
        rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_incl]
        dsimp only [ev, α]
        rw [StarAlgHom.comp_apply, torusPathPackSuccEval_incl, torusPathPackSuccEval_incl]
        change torusStepIncl ((t : ℝ) • θ) (eval t (pathGauge (fun j ↦ r j.castSucc) a)) = _
        rw [heval_pg]
        exact (torusGauge_stepIncl ((t : ℝ) • θ) ((t : ℝ) • r) (eval t a)).symm)
      (by
        change ev (torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
            (CrossedProductZ.shift rep α : B)) =
          torusGauge (n + 1) ((t : ℝ) • θ) ((t : ℝ) • r)
            (ev (CrossedProductZ.shift rep α : B))
        have hsh : torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
            (CrossedProductZ.shift rep α : B) =
            CrossedProductZ.incl rep α
              (centerIncl (pathPhase (r (Fin.last n)) : C(unitInterval, ℂ))) *
              (CrossedProductZ.shift rep α : B) := by
          rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_shift]; rfl
        have hev_sh : ev (CrossedProductZ.shift rep α : B) =
            (torusGen (n + 1) ((t : ℝ) • θ) (Fin.last n) :
              TorusModel (n + 1) ((t : ℝ) • θ)) :=
          torusPathPackSuccEval_shift hrep pathGauge θ eval heval_pg t
        have hev_inc : ev (CrossedProductZ.incl rep α
            (centerIncl (pathPhase (r (Fin.last n)) : C(unitInterval, ℂ)))) =
            torusPhase ((t : ℝ) * r (Fin.last n)) •
              (1 : TorusModel (n + 1) ((t : ℝ) • θ)) := by
          dsimp only [ev, α]
          rw [torusPathPackSuccEval_incl, heval_c, map_smul, map_one, pathPhase_apply]
        rw [hsh, map_mul, hev_inc, hev_sh, smul_mul_assoc, one_mul, torusGauge_gen]; rfl)
  exact DFunLike.congr_fun h x

/-- Inductive step helper for `TorusPathPack (n + 1) θ` with explicit typeclass parameters. -/
noncomputable def torusPathPackSuccAux {n : ℕ} {C : Type}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (rep : C →⋆ₐ[ℂ] (TorusPathHilbert n →L[ℂ] TorusPathHilbert n))
    (hrep : Function.Injective rep)
    (centerIncl : C(unitInterval, ℂ) →⋆ₐ[ℂ] C)
    (hc_comm₀ : ∀ f x, centerIncl f * x = x * centerIncl f)
    (gen : Fin n → unitary C)
    (pathGauge : (Fin n → ℝ) → (C ≃⋆ₐ[ℂ] C))
    (hpg0 : ∀ x, pathGauge 0 x = x)
    (hpga : ∀ r s x, pathGauge (r + s) x = pathGauge r (pathGauge s x))
    (hpgc : ∀ r f, pathGauge r (centerIncl f) = centerIncl f)
    (hpgg : ∀ r j, pathGauge r (gen j : C) =
      centerIncl (pathPhase (r j) : C(unitInterval, ℂ)) * (gen j : C))
    (eval : ∀ t : unitInterval, C →⋆ₐ[ℂ] TorusModel n (torusSubMat ((t : ℝ) • θ)))
    (heval_c : ∀ t f,
      eval t (centerIncl f) = f t • (1 : TorusModel n (torusSubMat ((t : ℝ) • θ))))
    (heval_g : ∀ t j, eval t (gen j : C) =
      (torusGen n (torusSubMat ((t : ℝ) • θ)) j :
        TorusModel n (torusSubMat ((t : ℝ) • θ))))
    (heval_pg : ∀ t r x,
      eval t (pathGauge r x) =
        torusGauge n (torusSubMat ((t : ℝ) • θ)) ((t : ℝ) • r) (eval t x))
    (heval_k0 : ∀ t, Function.Bijective (StarProjection.OrderedK0.map (eval t)))
    (heval_k1 : ∀ t, Function.Bijective (K1Group.map (eval t))) :
    TorusPathPack (n + 1) θ where
  carrier := CrossedProductZ rep (pathGauge (torusLastRow θ))
  instCStar := inferInstance
  instOrder := inferInstance
  instStarOrder := inferInstance
  rep := CrossedProductZ.val rep (pathGauge (torusLastRow θ))
  rep_inj := CrossedProductZ.val_injective rep (pathGauge (torusLastRow θ))
  centerIncl := (CrossedProductZ.incl rep (pathGauge (torusLastRow θ))).comp centerIncl
  center_comm := torusPathPackSucc_centerComm rep centerIncl hc_comm₀ pathGauge hpgc θ
  gen := Fin.snoc
    (fun j ↦
      Unitary.mapStarAlgHom (CrossedProductZ.incl rep (pathGauge (torusLastRow θ))) (gen j))
    (CrossedProductZ.shift rep (pathGauge (torusLastRow θ)))
  pathGauge := torusPathPackSuccGauge hrep centerIncl hc_comm₀ pathGauge hpg0 hpga hpgc θ
  pathGauge_zero x := DFunLike.congr_fun
    (torusPathPackSuccGaugeHom_zero hrep centerIncl hc_comm₀ pathGauge hpg0 hpga hpgc θ) x
  pathGauge_add r s x := (DFunLike.congr_fun
    (torusPathPackSuccGaugeHom_add hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r s) x).symm
  pathGauge_center r f := by
    change torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
      (CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) (centerIncl f)) = _
    rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_incl]
    change CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) (pathGauge _ (centerIncl f)) = _
    rw [hpgc]; rfl
  pathGauge_gen r j := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      change torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
        (CrossedProductZ.shift rep (pathGauge (torusLastRow θ)) : _) = _
      rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_shift]; rfl
    · simp only [Fin.snoc_castSucc]
      change torusPathPackSuccGaugeHom hrep centerIncl hc_comm₀ pathGauge hpga hpgc θ r
        (CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) (gen i : C)) = _
      rw [torusPathPackSuccGaugeHom, CrossedProductZ.lift_incl]
      change CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) (pathGauge _ (gen i : C)) = _
      rw [hpgg, map_mul]; rfl
  eval := torusPathPackSuccEval hrep pathGauge θ eval heval_pg
  eval_center t f := by
    change torusPathPackSuccEval hrep pathGauge θ eval heval_pg t
      (CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) (centerIncl f)) = _
    rw [torusPathPackSuccEval_incl, heval_c, map_smul, map_one]
  eval_gen t j := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact torusPathPackSuccEval_shift hrep pathGauge θ eval heval_pg t
    · simp only [Fin.snoc_castSucc, torusGen_castSucc]
      change torusPathPackSuccEval hrep pathGauge θ eval heval_pg t
        (CrossedProductZ.incl rep (pathGauge (torusLastRow θ)) (gen i : C)) = _
      rw [torusPathPackSuccEval_incl, heval_g]
  eval_pathGauge := torusPathPackSucc_eval_pathGauge hrep centerIncl hc_comm₀ pathGauge
    hpg0 hpga hpgc θ eval heval_c heval_pg
  eval_k0_bij t :=
    (CrossedProductZ.k0_k1_bijective_of_equivariant hrep (pathGauge (torusLastRow θ))
      (torusRep_injective n (torusSubMat ((t : ℝ) • θ)))
      (torusGauge n (torusSubMat ((t : ℝ) • θ)) (torusLastRow ((t : ℝ) • θ)))
      (eval t) (fun a ↦ heval_pg t (torusLastRow θ) a) (heval_k0 t) (heval_k1 t)).1
  eval_k1_bij t :=
    (CrossedProductZ.k0_k1_bijective_of_equivariant hrep (pathGauge (torusLastRow θ))
      (torusRep_injective n (torusSubMat ((t : ℝ) • θ)))
      (torusGauge n (torusSubMat ((t : ℝ) • θ)) (torusLastRow ((t : ℝ) • θ)))
      (eval t) (fun a ↦ heval_pg t (torusLastRow θ) a) (heval_k0 t) (heval_k1 t)).2

/-- Inductive step packaging `TorusPathPack (n + 1) θ` from `TorusPathPack n (torusSubMat θ)`. -/
noncomputable def torusPathPackSucc {n : ℕ}
    (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (prev : TorusPathPack n (torusSubMat θ)) : TorusPathPack (n + 1) θ :=
  @torusPathPackSuccAux n prev.carrier prev.instCStar prev.instOrder prev.instStarOrder
    θ prev.rep prev.rep_inj prev.centerIncl prev.center_comm prev.gen prev.pathGauge
    prev.pathGauge_zero prev.pathGauge_add prev.pathGauge_center prev.pathGauge_gen
    prev.eval prev.eval_center prev.eval_gen prev.eval_pathGauge
    prev.eval_k0_bij prev.eval_k1_bij

/-- Recursive construction of the linear path bundle package along $t \mapsto t\theta$. -/
noncomputable def torusPathPack (n : ℕ) :
    (θ : Matrix (Fin n) (Fin n) ℝ) → TorusPathPack n θ :=
  Nat.rec (motive := fun n ↦ (θ : Matrix (Fin n) (Fin n) ℝ) → TorusPathPack n θ)
    (fun θ ↦ torusPathPackZero θ)
    (fun _ ih θ ↦ torusPathPackSucc θ (ih (torusSubMat θ)))
    n

/-- Continuous linear path bundle over $[0, 1]$ with fiber `TorusModel n (t • θ)` at $t$. -/
abbrev TorusPathBundle (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) : Type :=
  (torusPathPack n θ).carrier

/-- Canonical `CStarAlgebra` instance on `TorusPathBundle n θ`. -/
noncomputable instance instCStarAlgebraTorusPathBundle (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    CStarAlgebra (TorusPathBundle n θ) :=
  (torusPathPack n θ).instCStar

/-- Canonical `PartialOrder` instance on `TorusPathBundle n θ`. -/
noncomputable instance instPartialOrderTorusPathBundle (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    PartialOrder (TorusPathBundle n θ) :=
  (torusPathPack n θ).instOrder

/-- Canonical `StarOrderedRing` instance on `TorusPathBundle n θ`. -/
noncomputable instance instStarOrderedRingTorusPathBundle
    (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    StarOrderedRing (TorusPathBundle n θ) :=
  (torusPathPack n θ).instStarOrder

/-- Central embedding $C([0, 1], \mathbb{C}) \hookrightarrow$ `TorusPathBundle n θ`. -/
noncomputable def torusPathCenterIncl (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] TorusPathBundle n θ :=
  (torusPathPack n θ).centerIncl

/-- Elements in the image of `torusPathCenterIncl` lie in the center of `TorusPathBundle n θ`. -/
lemma torusPathCenterIncl_comm (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ)
    (f : C(unitInterval, ℂ)) (x : TorusPathBundle n θ) :
    torusPathCenterIncl n θ f * x = x * torusPathCenterIncl n θ f :=
  (torusPathPack n θ).center_comm f x

/-- Global generating unitaries of `TorusPathBundle n θ`. -/
noncomputable def torusPathGen (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → unitary (TorusPathBundle n θ) :=
  (torusPathPack n θ).gen

/-- Path gauge automorphism action on `TorusPathBundle n θ`. -/
noncomputable def torusPathGauge (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    TorusPathBundle n θ ≃⋆ₐ[ℂ] TorusPathBundle n θ :=
  (torusPathPack n θ).pathGauge r

/-- The path gauge automorphism at parameter $0$ acts as the identity. -/
lemma torusPathGauge_zero (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (x : TorusPathBundle n θ) :
    torusPathGauge n θ 0 x = x := (torusPathPack n θ).pathGauge_zero x

/-- Additivity of the path gauge action in its parameter. -/
lemma torusPathGauge_add (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r s : Fin n → ℝ)
    (x : TorusPathBundle n θ) :
    torusPathGauge n θ (r + s) x = torusPathGauge n θ r (torusPathGauge n θ s x) :=
  (torusPathPack n θ).pathGauge_add r s x

/-- The path gauge action fixes the central subalgebra $C([0, 1], \mathbb{C})$ pointwise. -/
lemma torusPathGauge_center (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (f : C(unitInterval, ℂ)) :
    torusPathGauge n θ r (torusPathCenterIncl n θ f) = torusPathCenterIncl n θ f :=
  (torusPathPack n θ).pathGauge_center r f

/-- Action of `torusPathGauge` on the $j$-th global unitary generator. -/
@[simp] lemma torusPathGauge_gen (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (j : Fin n) :
    torusPathGauge n θ r (torusPathGen n θ j : TorusPathBundle n θ) =
      torusPathCenterIncl n θ (pathPhase (r j) : C(unitInterval, ℂ)) *
        (torusPathGen n θ j : TorusPathBundle n θ) :=
  (torusPathPack n θ).pathGauge_gen r j

/-- Fiber evaluation $\mathrm{ev}_t : \mathrm{TorusPathBundle}\,n\,\theta \to A_{t\theta}$. -/
noncomputable def torusPathEval (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (t : unitInterval) :
    TorusPathBundle n θ →⋆ₐ[ℂ] TorusModel n ((t : ℝ) • θ) :=
  (torusPathPack n θ).eval t

/-- Fiber evaluation at $t$ maps `torusPathCenterIncl f` to the scalar $f(t) \cdot 1$. -/
@[simp] lemma torusPathEval_centerIncl (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ)
    (t : unitInterval) (f : C(unitInterval, ℂ)) :
    torusPathEval n θ t (torusPathCenterIncl n θ f) =
      f t • (1 : TorusModel n ((t : ℝ) • θ)) :=
  (torusPathPack n θ).eval_center t f

/-- Fiber evaluation at $t$ sends the $j$-th global unitary generator to the fiber generator. -/
@[simp] lemma torusPathEval_gen (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ)
    (t : unitInterval) (j : Fin n) :
    torusPathEval n θ t (torusPathGen n θ j : TorusPathBundle n θ) =
      (torusGen n ((t : ℝ) • θ) j : TorusModel n ((t : ℝ) • θ)) :=
  (torusPathPack n θ).eval_gen t j

/-- **ELPW Fiber $K_0$-Rigidity for the linear path bundle**: every fiber evaluation
$\mathrm{ev}_t$ induces a bijection on $K_0$. -/
theorem torusPathEval_k0_bijective (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (t : unitInterval) :
    Function.Bijective (StarProjection.OrderedK0.map (torusPathEval n θ t)) :=
  (torusPathPack n θ).eval_k0_bij t

/-- Every fiber evaluation $\mathrm{ev}_t$ induces a bijection on $K_1$. -/
theorem torusPathEval_k1_bijective (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (t : unitInterval) :
    Function.Bijective (K1Group.map (torusPathEval n θ t)) :=
  (torusPathPack n θ).eval_k1_bij t

/-- Canonical step inclusion
`TorusPathBundle n (torusSubMat θ) →⋆ₐ[ℂ] TorusPathBundle (n + 1) θ`. -/
noncomputable def torusPathStepIncl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    TorusPathBundle n (torusSubMat θ) →⋆ₐ[ℂ] TorusPathBundle (n + 1) θ :=
  CrossedProductZ.incl (torusPathPack n (torusSubMat θ)).rep
    (torusPathGauge n (torusSubMat θ) (torusLastRow θ))

/-- Trigonometric polynomial in the top variable of `TorusPathBundle (n + 1) θ`. -/
noncomputable def torusPathStepPoly {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℤ →₀ TorusPathBundle n (torusSubMat θ)) : TorusPathBundle (n + 1) θ :=
  CrossedProductZ.poly (torusPathPack n (torusSubMat θ)).rep
    (torusPathGauge n (torusSubMat θ) (torusLastRow θ)) c

/-- The first $n$ global generators of `TorusPathBundle (n + 1) θ` are the images of the
$n$-torus bundle generators under `torusPathStepIncl`. -/
@[simp] lemma torusPathGen_castSucc {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) :
    (torusPathGen (n + 1) θ i.castSucc : TorusPathBundle (n + 1) θ) =
      torusPathStepIncl θ (torusPathGen n (torusSubMat θ) i :
        TorusPathBundle n (torusSubMat θ)) :=
  congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ ↦ unitary (TorusPathBundle (n + 1) θ)) _ _ i)

/-- The last global generator of `TorusPathBundle (n + 1) θ` is the crossed-product shift
unitary. -/
@[simp] lemma torusPathGen_last {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    torusPathGen (n + 1) θ (Fin.last n) =
      CrossedProductZ.shift (torusPathPack n (torusSubMat θ)).rep
        (torusPathGauge n (torusSubMat θ) (torusLastRow θ)) :=
  Fin.snoc_last (α := fun _ ↦ unitary (TorusPathBundle (n + 1) θ))
    (CrossedProductZ.shift (torusPathPack n (torusSubMat θ)).rep
      (torusPathGauge n (torusSubMat θ) (torusLastRow θ)))
    (fun j ↦ Unitary.mapStarAlgHom (torusPathStepIncl θ) (torusPathGen n (torusSubMat θ) j))

/-- Expansion of `torusPathStepPoly θ c` as a finite sum over powers of the top generator. -/
lemma torusPathStepPoly_eq_sum {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : ℤ →₀ TorusPathBundle n (torusSubMat θ)) :
    torusPathStepPoly θ c = c.sum fun k a ↦
      ((torusPathGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusPathBundle (n + 1) θ)) :
        TorusPathBundle (n + 1) θ) * torusPathStepIncl θ a := by
  simp_rw [torusPathGen_last]
  exact CrossedProductZ.poly_eq_sum (torusPathPack n (torusSubMat θ)).rep
    (torusPathGauge n (torusSubMat θ) (torusLastRow θ)) c

/-- Density of `torusPathStepPoly θ` in `TorusPathBundle (n + 1) θ`. -/
lemma dense_range_torusPathStepPoly {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    DenseRange (torusPathStepPoly θ) :=
  CrossedProductZ.dense_range_poly (torusPathPack n (torusSubMat θ)).rep
    (torusPathGauge n (torusSubMat θ) (torusLastRow θ))

/-- Commutation relation between integer powers of the top bundle generator and elements of the
sub-bundle image. -/
lemma torusPathGen_last_zpow_mul_incl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : ℤ) (a : TorusPathBundle n (torusSubMat θ)) :
    ((torusPathGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusPathBundle (n + 1) θ)) :
      TorusPathBundle (n + 1) θ) * torusPathStepIncl θ a =
      torusPathStepIncl θ (autZp (torusPathGauge n (torusSubMat θ) (torusLastRow θ)) k a) *
        ((torusPathGen (n + 1) θ (Fin.last n) ^ k : unitary (TorusPathBundle (n + 1) θ)) :
          TorusPathBundle (n + 1) θ) := by
  rw [torusPathGen_last]
  exact shift_zpow_mul_incl (torusPathPack n (torusSubMat θ)).rep
    (torusPathGauge n (torusSubMat θ) (torusLastRow θ)) k a

/-- Ordered monomial $U_0^{k_0} \cdots U_{n-1}^{k_{n-1}}$ in `TorusPathBundle n θ`. -/
noncomputable def torusPathMonomial
    (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) :
    TorusPathBundle n θ :=
  ((List.ofFn fun j : Fin n ↦ (torusPathGen n θ j ^ k j : unitary (TorusPathBundle n θ))).prod :
    TorusPathBundle n θ)

/-- Fiber evaluation at $t$ sends ordered bundle monomials to ordered fiber monomials. -/
lemma torusPathEval_monomial (n : ℕ) (θ : Matrix (Fin n) (Fin n) ℝ) (t : unitInterval)
    (k : Fin n → ℤ) :
    torusPathEval n θ t (torusPathMonomial n θ k) = torusMonomial n ((t : ℝ) • θ) k := by
  rw [torusPathMonomial, torusMonomial_def]
  have hmap : ∀ l : List (unitary (TorusPathBundle n θ)),
      torusPathEval n θ t (l.prod : TorusPathBundle n θ) =
        ((l.map (Unitary.mapStarAlgHom (torusPathEval n θ t))).prod :
          TorusModel n ((t : ℝ) • θ)) := by
    intro l
    induction l with
    | nil => simp
    | cons a s ih => simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul, ih]; rfl
  rw [hmap, List.map_ofFn]
  congr 2; congr 1; funext j
  change Unitary.mapStarAlgHom (torusPathEval n θ t) (torusPathGen n θ j ^ k j) =
    torusGen n ((t : ℝ) • θ) j ^ k j
  rw [map_zpow]
  exact congrArg (· ^ k j) (Subtype.ext (torusPathEval_gen n θ t j))

private lemma pathGauge_zpow_gen {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (j : Fin n) (m : ℤ) :
    torusPathGauge n θ r
        ((torusPathGen n θ j ^ m : unitary (TorusPathBundle n θ)) : TorusPathBundle n θ) =
      torusPathCenterIncl n θ (pathPhase ((m : ℝ) * r j) : C(unitInterval, ℂ)) *
        ((torusPathGen n θ j ^ m : unitary (TorusPathBundle n θ)) : TorusPathBundle n θ) := by
  induction m using Int.induction_on with
  | zero => simp [pathPhase_zero]
  | succ k ih =>
    rw [zpow_add_one, Submonoid.coe_mul, map_mul, ih, torusPathGauge_gen]
    let p1 := torusPathCenterIncl n θ (pathPhase (((k : ℤ) : ℝ) * r j) : C(unitInterval, ℂ))
    let p2 := torusPathCenterIncl n θ (pathPhase (r j) : C(unitInterval, ℂ))
    let uk : TorusPathBundle n θ := (torusPathGen n θ j ^ (k : ℤ) : unitary _)
    let u : TorusPathBundle n θ := torusPathGen n θ j
    have hcomm : uk * p2 = p2 * uk := (torusPathCenterIncl_comm n θ _ uk).symm
    calc (p1 * uk) * (p2 * u) = (p1 * p2) * (uk * u) := by
          rw [mul_assoc, ← mul_assoc uk p2, hcomm, mul_assoc, mul_assoc]
      _ = _ := by
          dsimp only [p1, p2]; rw [← map_mul, ← pathPhase_add]
          have hre : (((k : ℤ) : ℝ) * r j + r j) = (((k : ℤ) + 1 : ℤ) : ℝ) * r j := by
            push_cast; ring
          rw [hre]
  | pred k ih =>
    rw [zpow_sub_one, Submonoid.coe_mul, map_mul, ih]
    have hinv : torusPathGauge n θ r
        (((torusPathGen n θ j)⁻¹ : unitary (TorusPathBundle n θ)) : TorusPathBundle n θ) =
        torusPathCenterIncl n θ (pathPhase (-r j) : C(unitInterval, ℂ)) *
          (((torusPathGen n θ j)⁻¹ : unitary (TorusPathBundle n θ)) :
            TorusPathBundle n θ) := by
      change torusPathGauge n θ r (star (torusPathGen n θ j : _)) = _
      rw [map_star, torusPathGauge_gen, star_mul, ← map_star]
      have hst : star (pathPhase (r j) : C(unitInterval, ℂ)) =
          (pathPhase (-r j) : C(unitInterval, ℂ)) := by
        ext t; simp [torusPhase_neg]
      rw [hst, ← torusPathCenterIncl_comm]; rfl
    rw [hinv]
    let p1 := torusPathCenterIncl n θ
      (pathPhase (((-(k : ℤ) : ℤ) : ℝ) * r j) : C(unitInterval, ℂ))
    let p2 := torusPathCenterIncl n θ (pathPhase (-r j) : C(unitInterval, ℂ))
    let uk : TorusPathBundle n θ := (torusPathGen n θ j ^ (-(k : ℤ)) : unitary _)
    let ui : TorusPathBundle n θ := ((torusPathGen n θ j)⁻¹ : unitary _)
    have hcomm : uk * p2 = p2 * uk := (torusPathCenterIncl_comm n θ _ uk).symm
    calc (p1 * uk) * (p2 * ui) = (p1 * p2) * (uk * ui) := by
          rw [mul_assoc, ← mul_assoc uk p2, hcomm, mul_assoc, mul_assoc]
      _ = _ := by
          dsimp only [p1, p2]; rw [← map_mul, ← pathPhase_add]
          have hre : (((-(k : ℤ) : ℤ) : ℝ) * r j + -r j) =
              (((-(k : ℤ) - 1 : ℤ) : ℝ)) * r j := by
            push_cast; ring
          rw [hre]

private lemma torusPathMonomial_succ {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1) → ℤ) :
    torusPathMonomial (n + 1) θ k =
      torusPathStepIncl θ (torusPathMonomial n (torusSubMat θ) (fun i ↦ k i.castSucc)) *
        ((torusPathGen (n + 1) θ (Fin.last n) ^ k (Fin.last n) :
          unitary (TorusPathBundle (n + 1) θ)) : TorusPathBundle (n + 1) θ) := by
  dsimp only [torusPathMonomial]
  rw [List.ofFn_succ', List.prod_concat, Submonoid.coe_mul]
  congr 1
  have hmap : ∀ l : List (unitary (TorusPathBundle n (torusSubMat θ))),
      ((l.map (Unitary.mapStarAlgHom (torusPathStepIncl θ))).prod :
        TorusPathBundle (n + 1) θ) =
        torusPathStepIncl θ (l.prod : TorusPathBundle n (torusSubMat θ)) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul, ih]; rfl
  have hlist : (List.ofFn fun i : Fin n ↦
      (torusPathGen (n + 1) θ i.castSucc ^ k i.castSucc :
        unitary (TorusPathBundle (n + 1) θ))) =
      (List.ofFn fun i : Fin n ↦
        (torusPathGen n (torusSubMat θ) i ^ k i.castSucc :
          unitary (TorusPathBundle n (torusSubMat θ)))).map
        (Unitary.mapStarAlgHom (torusPathStepIncl θ)) := by
    rw [List.map_ofFn]
    congr 1; funext i
    change torusPathGen (n + 1) θ i.castSucc ^ k i.castSucc =
      Unitary.mapStarAlgHom (torusPathStepIncl θ)
        (torusPathGen n (torusSubMat θ) i ^ k i.castSucc)
    rw [map_zpow]
    exact congrArg (· ^ k i.castSucc) (Subtype.ext (torusPathGen_castSucc θ i))
  rw [hlist, hmap]

private lemma torusPathStepIncl_centerIncl {n : ℕ} (θ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (f : C(unitInterval, ℂ)) :
    torusPathStepIncl θ (torusPathCenterIncl n (torusSubMat θ) f) =
      torusPathCenterIncl (n + 1) θ f := rfl

private lemma pathGauge_list_prod {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (k : Fin n → ℤ) : ∀ l : List (Fin n),
    torusPathGauge n θ r
        (((l.map fun j ↦ (torusPathGen n θ j ^ k j : unitary (TorusPathBundle n θ))).prod :
          unitary (TorusPathBundle n θ)) : TorusPathBundle n θ) =
      torusPathCenterIncl n θ
        (pathPhase ((l.map fun j ↦ (k j : ℝ) * r j).sum) : C(unitInterval, ℂ)) *
        (((l.map fun j ↦ (torusPathGen n θ j ^ k j : unitary (TorusPathBundle n θ))).prod :
          unitary (TorusPathBundle n θ)) : TorusPathBundle n θ)
  | [] => by
    change torusPathGauge n θ r 1 =
      torusPathCenterIncl n θ (pathPhase (0 : ℝ) : C(unitInterval, ℂ)) * 1
    rw [map_one, pathPhase_zero, map_one, one_mul]
  | j :: js => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Submonoid.coe_mul, map_mul,
      pathPhase_add, pathGauge_zpow_gen, pathGauge_list_prod θ r k js]
    let p1 := torusPathCenterIncl n θ (pathPhase ((k j : ℝ) * r j) : C(unitInterval, ℂ))
    let p2 := torusPathCenterIncl n θ
      (pathPhase ((js.map fun i ↦ (k i : ℝ) * r i).sum) : C(unitInterval, ℂ))
    let a : TorusPathBundle n θ := (torusPathGen n θ j ^ k j : unitary _)
    let b : TorusPathBundle n θ :=
      ((js.map fun i ↦ (torusPathGen n θ i ^ k i : unitary (TorusPathBundle n θ))).prod : _)
    change (p1 * a) * (p2 * b) = (p1 * p2) * (a * b)
    have hcomm : a * p2 = p2 * a := (torusPathCenterIncl_comm n θ _ a).symm
    rw [mul_assoc, ← mul_assoc a p2, hcomm, mul_assoc, mul_assoc]

private lemma pathGauge_monomial {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (k : Fin n → ℤ) :
    torusPathGauge n θ r (torusPathMonomial n θ k) =
      torusPathCenterIncl n θ
        (pathPhase (∑ j : Fin n, (k j : ℝ) * r j) : C(unitInterval, ℂ)) *
        torusPathMonomial n θ k := by
  have hsum : (∑ j : Fin n, (k j : ℝ) * r j) =
      ((List.finRange n).map fun j ↦ (k j : ℝ) * r j).sum := by
    rw [← List.sum_ofFn, List.ofFn_eq_map]
  rw [torusPathMonomial, List.ofFn_eq_map, hsum]
  exact pathGauge_list_prod θ r k (List.finRange n)

private lemma autPow_pathGauge {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (m : ℤ) (a : TorusPathBundle n θ) :
    autZp (torusPathGauge n θ r) m a = torusPathGauge n θ ((m : ℝ) • r) a := by
  induction m using Int.induction_on with
  | zero => simp [torusPathGauge_zero]
  | succ k ih =>
    rw [autPow_apply_succ, ih, ← torusPathGauge_add]
    have hvec : r + ((k : ℤ) : ℝ) • r = (((k : ℤ) + 1 : ℤ) : ℝ) • r :=
      funext fun j ↦ by
        change r j + ((k : ℤ) : ℝ) * r j = (((k : ℤ) + 1 : ℤ) : ℝ) * r j
        push_cast; ring
    rw [hvec]
  | pred k ih =>
    have hsymm : (torusPathGauge n θ r).symm = torusPathGauge n θ (-r) :=
      StarAlgEquiv.ext fun x ↦ (torusPathGauge n θ r).injective (by
        change torusPathGauge n θ r ((torusPathGauge n θ r).symm x) =
          torusPathGauge n θ r (torusPathGauge n θ (-r) x)
        rw [(torusPathGauge n θ r).apply_symm_apply, ← torusPathGauge_add, add_neg_cancel,
          torusPathGauge_zero])
    rw [autPow_apply_pred, ih, hsymm, ← torusPathGauge_add]
    have hvec : -r + ((-(k : ℤ) : ℤ) : ℝ) • r = (((-(k : ℤ) - 1 : ℤ) : ℝ)) • r :=
      funext fun j ↦ by
        change -r j + ((-(k : ℤ) : ℤ) : ℝ) * r j = (((-(k : ℤ) - 1 : ℤ) : ℝ)) * r j
        push_cast; ring
    rw [hvec]

/-- Finite trigonometric polynomials with coefficients in $C([0, 1], \mathbb{C})$ are dense in
`TorusPathBundle n θ`. -/
theorem torusPathPoly_dense : ∀ {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (x : TorusPathBundle n θ) {ε : ℝ}, 0 < ε →
    ∃ c : (Fin n → ℤ) →₀ C(unitInterval, ℂ),
      ‖x - c.sum fun k f ↦ torusPathCenterIncl n θ f * torusPathMonomial n θ k‖ < ε
  | 0, θ, x, ε, hε => by
    let f : C(unitInterval, ℂ) := x
    refine ⟨Finsupp.single 0 f, ?_⟩
    rw [Finsupp.sum_single_index (by simp)]
    have h1 : torusPathCenterIncl 0 θ f * torusPathMonomial 0 θ 0 = x := by
      change f * 1 = f; exact mul_one f
    rw [h1, sub_self, norm_zero]
    exact hε
  | n + 1, θ, x, ε, hε => by
    obtain ⟨y, hy_ball, ⟨p, rfl⟩⟩ := Metric.dense_iff.mp (dense_range_torusPathStepPoly θ)
      x (ε / 2) (half_pos hε)
    have hxy : ‖x - torusPathStepPoly θ p‖ < ε / 2 := by
      rw [norm_sub_rev]
      simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball
    let N : ℕ := p.support.card + 1
    have hN : (0 : ℝ) < N := by positivity
    have happrox : ∀ m : ℤ, ∃ c : (Fin n → ℤ) →₀ C(unitInterval, ℂ),
        ‖p m - c.sum fun k f ↦
          torusPathCenterIncl n (torusSubMat θ) f * torusPathMonomial n (torusSubMat θ) k‖ <
          ε / (2 * N) :=
      fun m ↦ torusPathPoly_dense (torusSubMat θ) (p m) (by positivity)
    let cm (m : ℤ) : (Fin n → ℤ) →₀ C(unitInterval, ℂ) := (happrox m).choose
    have hcm (m : ℤ) :
        ‖p m - (cm m).sum fun k f ↦
          torusPathCenterIncl n (torusSubMat θ) f * torusPathMonomial n (torusSubMat θ) k‖ <
          ε / (2 * N) :=
      (happrox m).choose_spec
    let c : (Fin (n + 1) → ℤ) →₀ C(unitInterval, ℂ) :=
      p.support.sum fun m ↦ (cm m).sum fun k f ↦
        Finsupp.single (Fin.snoc k m)
          (f * (pathPhase (∑ i : Fin n, (k i : ℝ) * ((m : ℝ) * torusLastRow θ i)) :
            C(unitInterval, ℂ)))
    let evalSum : ((Fin (n + 1) → ℤ) →₀ C(unitInterval, ℂ)) →+
        TorusPathBundle (n + 1) θ :=
      Finsupp.liftAddHom fun K ↦
        { toFun := fun f ↦ torusPathCenterIncl (n + 1) θ f * torusPathMonomial (n + 1) θ K
          map_zero' := by simp
          map_add' := fun f g ↦ by rw [map_add, add_mul] }
    have hevalSum : ∀ g : (Fin (n + 1) → ℤ) →₀ C(unitInterval, ℂ),
        g.sum (fun K f ↦ torusPathCenterIncl (n + 1) θ f * torusPathMonomial (n + 1) θ K) =
          evalSum g := fun _ ↦ rfl
    have hcsum :
        c.sum (fun K f ↦ torusPathCenterIncl (n + 1) θ f * torusPathMonomial (n + 1) θ K) =
        ∑ m ∈ p.support,
          ((torusPathGen (n + 1) θ (Fin.last n) ^ m : unitary (TorusPathBundle (n + 1) θ)) :
            TorusPathBundle (n + 1) θ) *
            torusPathStepIncl θ
              ((cm m).sum fun k f ↦
                torusPathCenterIncl n (torusSubMat θ) f *
                  torusPathMonomial n (torusSubMat θ) k) := by
      rw [hevalSum]; dsimp only [c]; rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finsupp.sum, map_sum, Finsupp.sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finsupp.liftAddHom_apply_single]
      change torusPathCenterIncl (n + 1) θ
            (cm m k * (pathPhase (∑ i : Fin n, (k i : ℝ) * ((m : ℝ) * torusLastRow θ i)) :
              C(unitInterval, ℂ))) *
            torusPathMonomial (n + 1) θ (Fin.snoc k m) = _
      rw [torusPathMonomial_succ]
      have hsnoc_cast :
          (fun i : Fin n ↦ (Fin.snoc k m : Fin (n + 1) → ℤ) i.castSucc) = k := by
        funext i; simp only [Fin.snoc_castSucc]
      have hsnoc_last : (Fin.snoc k m : Fin (n + 1) → ℤ) (Fin.last n) = m := by
        simp only [Fin.snoc_last]
      rw [hsnoc_cast, hsnoc_last, torusPathGen_last_zpow_mul_incl, autPow_pathGauge, map_mul,
        map_mul, torusPathGauge_center, pathGauge_monomial, map_mul, map_mul,
        torusPathStepIncl_centerIncl, torusPathStepIncl_centerIncl, mul_assoc, mul_assoc,
        mul_assoc]
      rfl
    have hdiff : ‖torusPathStepPoly θ p -
        c.sum (fun K f ↦ torusPathCenterIncl (n + 1) θ f * torusPathMonomial (n + 1) θ K)‖ ≤
        ∑ m ∈ p.support,
          ‖p m - (cm m).sum fun k f ↦
            torusPathCenterIncl n (torusSubMat θ) f *
              torusPathMonomial n (torusSubMat θ) k‖ := by
      rw [torusPathStepPoly_eq_sum, Finsupp.sum, hcsum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [← mul_sub, ← map_sub]
      let um : TorusPathBundle (n + 1) θ :=
        (torusPathGen (n + 1) θ (Fin.last n) ^ m : unitary (TorusPathBundle (n + 1) θ))
      have hu1 : ‖um‖ ≤ 1 := by
        have h1 : ‖(1 : TorusPathBundle (n + 1) θ)‖ ≤ 1 := by
          have hs : ‖(1 : TorusPathBundle (n + 1) θ)‖ *
              ‖(1 : TorusPathBundle (n + 1) θ)‖ =
              ‖(1 : TorusPathBundle (n + 1) θ)‖ := by
            simpa using
              (CStarRing.norm_star_mul_self (x := (1 : TorusPathBundle (n + 1) θ))).symm
          nlinarith [norm_nonneg (1 : TorusPathBundle (n + 1) θ)]
        have hu : ‖um‖ * ‖um‖ = ‖(1 : TorusPathBundle (n + 1) θ)‖ := by
          rw [← CStarRing.norm_star_mul_self,
            Unitary.star_mul_self_of_mem (torusPathGen (n + 1) θ (Fin.last n) ^ m).2]
        nlinarith [norm_nonneg um]
      calc ‖um * torusPathStepIncl θ
              (p m - (cm m).sum fun k f ↦
                torusPathCenterIncl n (torusSubMat θ) f *
                  torusPathMonomial n (torusSubMat θ) k)‖
          ≤ ‖um‖ * ‖torusPathStepIncl θ
              (p m - (cm m).sum fun k f ↦
                torusPathCenterIncl n (torusSubMat θ) f *
                  torusPathMonomial n (torusSubMat θ) k)‖ := norm_mul_le _ _
        _ ≤ 1 * ‖p m - (cm m).sum fun k f ↦
              torusPathCenterIncl n (torusSubMat θ) f *
                torusPathMonomial n (torusSubMat θ) k‖ :=
            mul_le_mul hu1 (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hsum_lt : ∑ m ∈ p.support,
        ‖p m - (cm m).sum fun k f ↦
          torusPathCenterIncl n (torusSubMat θ) f * torusPathMonomial n (torusSubMat θ) k‖ <
          ε / 2 := by
      calc ∑ m ∈ p.support,
            ‖p m - (cm m).sum fun k f ↦
              torusPathCenterIncl n (torusSubMat θ) f * torusPathMonomial n (torusSubMat θ) k‖
          ≤ ∑ _m ∈ p.support, (ε / (2 * N)) := Finset.sum_le_sum fun m _ ↦ (hcm m).le
        _ = (p.support.card : ℝ) * (ε / (2 * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (N : ℝ) * (ε / (2 * N)) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            dsimp only [N]; push_cast; linarith
        _ = ε / 2 := by field_simp
    refine ⟨c, ?_⟩
    let s := c.sum fun K f ↦ torusPathCenterIncl (n + 1) θ f * torusPathMonomial (n + 1) θ K
    calc ‖x - s‖ = ‖(x - torusPathStepPoly θ p) + (torusPathStepPoly θ p - s)‖ := by
          abel_nf
      _ ≤ ‖x - torusPathStepPoly θ p‖ + ‖torusPathStepPoly θ p - s‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxy (hdiff.trans_lt hsum_lt)
      _ = ε := add_halves ε

end TorusPathBundleSection

end CStarAlgebra
