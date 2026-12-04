module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2FundBraiding
public import PaperLib.CategoryTheory.ModularTensorExtension.G2KacPeterson

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Fundamental Self-Duality, Singular Vectors, and Central Eigenvalues for $U_v(\mathfrak{g}_2)$

Building on `G2FundBraiding`, this module establishes:

- Structural associator/unitor `G2ModHom`s and module-homomorphism + naturality lifts
  (`leftPartialTraceDoubleBraidHom`, `leftPartialTraceDoubleBraid_natural`) for double-braiding
  left partial traces.
- Exact self-duality `(g2FundEv, g2FundCoev)` of the $7$-dimensional fundamental representation
  $V = V(\omega_1)$: `G2ModHom` invariance, both snake equations, quantum dimension, braiding
  eigenvalue `v⁻¹²`, and subring specialization (`mapMat`).
- Four explicit singular vectors `g2SingW1`, `g2SingW2`, `g2SingW3`, `g2SingW4` in $V \otimes V$.
- Exact central double-braiding operators `g2Char1OpHom` (from $V$) and `g2Char2OpHom` (from the
  adjoint projector `g2AdjProj` on $V \otimes V$), acting on any singular vector of weight `μ` by
  the Kac--Peterson character scalars `g2Char1 (v : F) μ` and `g2Char2 (v : F) μ`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

/-! ### 1. Structural Homomorphisms and Double-Braid Partial Trace Naturality -/

section StructuralHoms

variable {F : Type*} [Field F] {v : Fˣ}

/-- Associator `(M ⊗ N) ⊗ P → M ⊗ (N ⊗ P)` as a `G2ModHom`. -/
def g2AssocHom (M N P : G2WeightMod F v) :
    G2ModHom ((M.tensor N).tensor P) (M.tensor (N.tensor P)) where
  toFun := assocLin
  map_wt := fun ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩ h ↦ by
    change assocLin (F := F) (Pi.single ((a, b), c) (1 : F)) (a', (b', c')) ≠ 0 at h
    rw [assocLin_single] at h
    have heq : (a', (b', c')) = (a, (b, c)) := by
      by_contra hne; exact h (Pi.single_eq_of_ne hne 1)
    rcases Prod.mk.inj heq with ⟨rfl, hbc⟩
    rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    change M.wt a' + (N.wt b' + P.wt c') = M.wt a' + N.wt b' + P.wt c'
    exact (add_assoc _ _ _).symm
  map_E i := by
    let idP : Module.End F (P.ι → F) := LinearMap.id
    let idNP : Module.End F (N.ι × P.ι → F) := LinearMap.id
    let kMN : Module.End F (M.ι × N.ι → F) := (M.tensor N).opK i
    have hkMN : kMN = diagEnd (fun p : M.ι × N.ι ↦
        (v : F) ^ g2WeightForm3 (M.wt p.1 + N.wt p.2) (g2SimpleRoot i)) :=
      G2WeightMod.opK_eq_diag (M.tensor N) i
    have hK : kMN = kronMap (M.opK i) (N.opK i) := by
      refine linMap_ext_single fun ⟨a, b⟩ ⟨a', b'⟩ ↦ ?_
      rw [hkMN, diagEnd_apply, kronMap_single, G2WeightMod.opK_eq_diag M,
        G2WeightMod.opK_eq_diag N, diagEnd_apply, diagEnd_apply]
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases ha : a' = a
      · by_cases hb : b' = b
        · subst ha; subst hb
          simp only [and_self, ↓reduceIte, mul_one]
          rw [← zpow_add₀ v.ne_zero]; congr 1
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        · simp [ha, hb]
      · simp [ha]
    let eL : Module.End F (((M.ι × N.ι) × P.ι) → F) :=
      kronMap (tensorActE M N i) idP + kronMap kMN (P.actE i)
    let eR : Module.End F ((M.ι × (N.ι × P.ι)) → F) :=
      kronMap (M.actE i) idNP + kronMap (M.opK i) (tensorActE N P i)
    change assocLin ∘ₗ eL = eR ∘ₗ assocLin
    dsimp only [eL, eR]
    rw [hK, tensorActE_def, tensorActE_def, kronMap_add_left, kronMap_add_right,
      LinearMap.comp_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp,
      assocLin_comp_kronMap, assocLin_comp_kronMap, assocLin_comp_kronMap]
    have hid : kronMap (LinearMap.id : Module.End F (N.ι → F)) idP = idNP := kronMap_id
    rw [hid, add_assoc]
  map_F i := by
    let idMN : Module.End F (M.ι × N.ι → F) := LinearMap.id
    let idM : Module.End F (M.ι → F) := LinearMap.id
    let kNP : Module.End F (N.ι × P.ι → F) := (N.tensor P).opKInv i
    have hkNP : kNP = diagEnd (fun p : N.ι × P.ι ↦
        (v : F) ^ (-g2WeightForm3 (N.wt p.1 + P.wt p.2) (g2SimpleRoot i))) :=
      G2WeightMod.opKInv_eq_diag (N.tensor P) i
    have hKi : kNP = kronMap (N.opKInv i) (P.opKInv i) := by
      refine linMap_ext_single fun ⟨b, c⟩ ⟨b', c'⟩ ↦ ?_
      rw [hkNP, diagEnd_apply, kronMap_single, G2WeightMod.opKInv_eq_diag N,
        G2WeightMod.opKInv_eq_diag P, diagEnd_apply, diagEnd_apply]
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases hb : b' = b
      · by_cases hc : c' = c
        · subst hb; subst hc
          simp only [and_self, ↓reduceIte, mul_one]
          rw [← zpow_add₀ v.ne_zero]; congr 1
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        · simp [hb, hc]
      · simp [hb]
    let fL : Module.End F (((M.ι × N.ι) × P.ι) → F) :=
      kronMap (tensorActF M N i) (P.opKInv i) + kronMap idMN (P.actF i)
    let fR : Module.End F ((M.ι × (N.ι × P.ι)) → F) :=
      kronMap (M.actF i) kNP + kronMap idM (tensorActF N P i)
    change assocLin ∘ₗ fL = fR ∘ₗ assocLin
    dsimp only [fL, fR]
    rw [hKi, tensorActF_def, tensorActF_def, kronMap_add_left, kronMap_add_right,
      LinearMap.comp_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp,
      assocLin_comp_kronMap, assocLin_comp_kronMap]
    have hid : idMN = kronMap idM (LinearMap.id : Module.End F (N.ι → F)) := kronMap_id.symm
    rw [hid, assocLin_comp_kronMap, add_assoc]

/-- Inverse associator `M ⊗ (N ⊗ P) → (M ⊗ N) ⊗ P` as a `G2ModHom`. -/
def g2AssocInvHom (M N P : G2WeightMod F v) :
    G2ModHom (M.tensor (N.tensor P)) ((M.tensor N).tensor P) where
  toFun := assocLinInv
  map_wt := fun ⟨a, ⟨b, c⟩⟩ ⟨⟨a', b'⟩, c'⟩ h ↦ by
    change assocLinInv (F := F) (Pi.single (a, (b, c)) (1 : F)) ((a', b'), c') ≠ 0 at h
    rw [assocLinInv_single] at h
    have heq : ((a', b'), c') = ((a, b), c) := by
      by_contra hne; exact h (Pi.single_eq_of_ne hne 1)
    rcases Prod.mk.inj heq with ⟨hab, rfl⟩
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    change M.wt a' + N.wt b' + P.wt c' = M.wt a' + (N.wt b' + P.wt c')
    exact add_assoc _ _ _
  map_E i := by
    let eL : Module.End F (((M.ι × N.ι) × P.ι) → F) := ((M.tensor N).tensor P).actE i
    let eR : Module.End F ((M.ι × (N.ι × P.ι)) → F) := (M.tensor (N.tensor P)).actE i
    have hE : assocLin ∘ₗ eL = eR ∘ₗ assocLin := (g2AssocHom M N P).map_E i
    change assocLinInv ∘ₗ eR = eL ∘ₗ assocLinInv
    calc assocLinInv ∘ₗ eR
        = (assocLinInv ∘ₗ eR ∘ₗ assocLin) ∘ₗ assocLinInv := by
          simp only [LinearMap.comp_assoc, assocLin_comp_inv, LinearMap.comp_id]
      _ = (assocLinInv ∘ₗ assocLin ∘ₗ eL) ∘ₗ assocLinInv := by rw [← hE]
      _ = eL ∘ₗ assocLinInv := by
          simp only [← LinearMap.comp_assoc, assocLinInv_comp, LinearMap.id_comp]
  map_F i := by
    let fL : Module.End F (((M.ι × N.ι) × P.ι) → F) := ((M.tensor N).tensor P).actF i
    let fR : Module.End F ((M.ι × (N.ι × P.ι)) → F) := (M.tensor (N.tensor P)).actF i
    have hF : assocLin ∘ₗ fL = fR ∘ₗ assocLin := (g2AssocHom M N P).map_F i
    change assocLinInv ∘ₗ fR = fL ∘ₗ assocLinInv
    calc assocLinInv ∘ₗ fR
        = (assocLinInv ∘ₗ fR ∘ₗ assocLin) ∘ₗ assocLinInv := by
          simp only [LinearMap.comp_assoc, assocLin_comp_inv, LinearMap.comp_id]
      _ = (assocLinInv ∘ₗ assocLin ∘ₗ fL) ∘ₗ assocLinInv := by rw [← hF]
      _ = fL ∘ₗ assocLinInv := by
          simp only [← LinearMap.comp_assoc, assocLinInv_comp, LinearMap.id_comp]

/-- Left unitor `1 ⊗ M → M` as a `G2ModHom`. -/
def g2LeftUnitorHom (M : G2WeightMod F v) :
    G2ModHom ((G2WeightMod.trivial F v).tensor M) M where
  toFun :=
    { toFun := fun x a ↦ x ((), a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_wt := fun ⟨u, a⟩ b h ↦ by
    cases u
    have hab : b = a := by
      by_contra hne; apply h
      change (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), b) = 0
      exact Pi.single_eq_of_ne (fun e ↦ hne (Prod.mk.inj e).2) 1
    rcases hab with rfl; change M.wt b = (0, 0) + M.wt b; simp
  map_E i := by
    let idM : Module.End F (M.ι → F) := LinearMap.id
    let tE : Module.End F (Unit → F) := (G2WeightMod.trivial F v).actE i
    let tK : Module.End F (Unit → F) := (G2WeightMod.trivial F v).opK i
    have htK : tK = diagEnd (fun _ : Unit ↦
        (v : F) ^ g2WeightForm3 (0, 0) (g2SimpleRoot i)) :=
      G2WeightMod.opK_eq_diag (G2WeightMod.trivial F v) i
    refine linMap_ext_single fun ⟨u, a⟩ b ↦ ?_
    cases u
    change (kronMap tE idM + kronMap tK (M.actE i))
        (Pi.single ((), a) (1 : F)) ((), b) =
      M.actE i (fun x ↦ (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)) b
    have hfun : (fun x ↦ (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)) =
        Pi.single a (1 : F) := by
      funext x; simp [Pi.single_apply]
    rw [hfun, LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single]
    have h0 : tE = 0 := rfl
    have hK : tK (Pi.single () (1 : F)) () = 1 := by
      rw [htK, diagEnd_apply]; simp [g2WeightForm3_eq]
    rw [h0, hK]; simp
  map_F i := by
    let idU : Module.End F (Unit → F) := LinearMap.id
    let tF : Module.End F (Unit → F) := (G2WeightMod.trivial F v).actF i
    refine linMap_ext_single fun ⟨u, a⟩ b ↦ ?_
    cases u
    change (kronMap tF (M.opKInv i) + kronMap idU (M.actF i))
        (Pi.single ((), a) (1 : F)) ((), b) =
      M.actF i (fun x ↦ (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)) b
    have hfun : (fun x ↦ (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)) =
        Pi.single a (1 : F) := by
      funext x; simp [Pi.single_apply]
    rw [hfun, LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single]
    have h0 : tF = 0 := rfl
    rw [h0]; simp [idU]

/-- Inverse left unitor `M → 1 ⊗ M` as a `G2ModHom`. -/
def g2LeftUnitorInvHom (M : G2WeightMod F v) :
    G2ModHom M ((G2WeightMod.trivial F v).tensor M) where
  toFun :=
    { toFun := fun x p ↦ x p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_wt := fun a ⟨u, b⟩ h ↦ by
    cases u
    have hab : b = a := by
      by_contra hne; exact h (Pi.single_eq_of_ne hne 1)
    rcases hab with rfl; change (0, 0) + M.wt b = M.wt b; simp
  map_E i := by
    let idM : Module.End F (M.ι → F) := LinearMap.id
    let tE : Module.End F (Unit → F) := (G2WeightMod.trivial F v).actE i
    let tK : Module.End F (Unit → F) := (G2WeightMod.trivial F v).opK i
    have htK : tK = diagEnd (fun _ : Unit ↦
        (v : F) ^ g2WeightForm3 (0, 0) (g2SimpleRoot i)) :=
      G2WeightMod.opK_eq_diag (G2WeightMod.trivial F v) i
    refine linMap_ext_single fun a ⟨u, b⟩ ↦ ?_
    cases u
    change M.actE i (Pi.single a (1 : F)) b =
      (kronMap tE idM + kronMap tK (M.actE i))
        (fun p ↦ (Pi.single a (1 : F) : M.ι → F) p.2) ((), b)
    have hfun : (fun p : Unit × M.ι ↦ (Pi.single a (1 : F) : M.ι → F) p.2) =
        Pi.single ((), a) (1 : F) := by
      funext ⟨u, x⟩; cases u; simp [Pi.single_apply]
    rw [hfun, LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single]
    have h0 : tE = 0 := rfl
    have hK : tK (Pi.single () (1 : F)) () = 1 := by
      rw [htK, diagEnd_apply]; simp [g2WeightForm3_eq]
    rw [h0, hK]; simp
  map_F i := by
    let idU : Module.End F (Unit → F) := LinearMap.id
    let tF : Module.End F (Unit → F) := (G2WeightMod.trivial F v).actF i
    refine linMap_ext_single fun a ⟨u, b⟩ ↦ ?_
    cases u
    change M.actF i (Pi.single a (1 : F)) b =
      (kronMap tF (M.opKInv i) + kronMap idU (M.actF i))
        (fun p ↦ (Pi.single a (1 : F) : M.ι → F) p.2) ((), b)
    have hfun : (fun p : Unit × M.ι ↦ (Pi.single a (1 : F) : M.ι → F) p.2) =
        Pi.single ((), a) (1 : F) := by
      funext ⟨u, x⟩; cases u; simp [Pi.single_apply]
    rw [hfun, LinearMap.add_apply, Pi.add_apply, kronMap_single, kronMap_single]
    have h0 : tF = 0 := rfl
    rw [h0]; simp [idU]

/-- Underlying linear evaluation functional `(N.ι × N.ι → F) →ₗ[F] F` extracted from a
`G2ModHom (N ⊗ N) 1`. -/
def g2EvFun {N : G2WeightMod F v}
    (evHom : G2ModHom (N.tensor N) (G2WeightMod.trivial F v)) :
    (N.ι × N.ι → F) →ₗ[F] F where
  toFun x := evHom.toFun x ()
  map_add' x y := congrFun (evHom.toFun.map_add x y) ()
  map_smul' s x := congrFun (evHom.toFun.map_smul s x) ()

/-- Underlying coevaluation vector `N.ι × N.ι → F` extracted from a `G2ModHom 1 (N ⊗ N)`. -/
def g2CoevVec {N : G2WeightMod F v}
    (coevHom : G2ModHom (G2WeightMod.trivial F v) (N.tensor N)) : N.ι × N.ι → F :=
  coevHom.toFun (Pi.single () 1)

/-- Left partial trace of double braiding as a `G2ModHom M M` when `ev` and `coev` are module
homomorphisms. -/
noncomputable def leftPartialTraceDoubleBraidHom (hv : ValidParam v) (N M : G2WeightMod F v)
    (evHom : G2ModHom (N.tensor N) (G2WeightMod.trivial F v))
    (coevHom : G2ModHom (G2WeightMod.trivial F v) (N.tensor N)) :
    G2ModHom M M :=
  (g2LeftUnitorHom M).comp <|
    (evHom.tensor (G2ModHom.id M)).comp <|
      (g2AssocInvHom N N M).comp <|
        ((G2ModHom.id N).tensor
          ((g2BraidingHom hv M N).comp (g2BraidingHom hv N M))).comp <|
          (g2AssocHom N N M).comp <|
            (coevHom.tensor (G2ModHom.id M)).comp (g2LeftUnitorInvHom M)

/-- The underlying linear map of `leftPartialTraceDoubleBraidHom` coincides with
`leftPartialTraceDoubleBraid`. -/
theorem leftPartialTraceDoubleBraidHom_toFun (hv : ValidParam v) (N M : G2WeightMod F v)
    (evHom : G2ModHom (N.tensor N) (G2WeightMod.trivial F v))
    (coevHom : G2ModHom (G2WeightMod.trivial F v) (N.tensor N)) :
    (leftPartialTraceDoubleBraidHom hv N M evHom coevHom).toFun =
      leftPartialTraceDoubleBraid N M (g2EvFun evHom) (g2CoevVec coevHom) := by
  let evL : (N.ι × N.ι → F) →ₗ[F] (Unit → F) := evHom.toFun
  let coL : (Unit → F) →ₗ[F] (N.ι × N.ι → F) := coevHom.toFun
  let luM : (Unit × M.ι → F) →ₗ[F] (M.ι → F) := (g2LeftUnitorHom M).toFun
  let luiM : (M.ι → F) →ₗ[F] (Unit × M.ι → F) := (g2LeftUnitorInvHom M).toFun
  let idM : Module.End F (M.ι → F) := LinearMap.id
  let idN : Module.End F (N.ι → F) := LinearMap.id
  let D : Module.End F (N.ι × M.ι → F) := g2Braiding M N ∘ₗ g2Braiding N M
  refine linMap_ext_single fun a a' ↦ ?_
  rw [leftPartialTraceDoubleBraid_apply]
  change luM ((kronMap evL idM) (assocLinInv ((kronMap idN D)
    (assocLin ((kronMap coL idM) (luiM (Pi.single a 1))))))) a' = _
  have h1 : luiM (Pi.single a 1) = Pi.single ((), a) 1 := by
    funext ⟨u, x⟩; cases u
    change (Pi.single a (1 : F) : M.ι → F) x =
      (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)
    simp [Pi.single_apply]
  rw [h1]
  have h2 : kronMap coL idM (Pi.single ((), a) 1) =
      ∑ p : N.ι × N.ι, coL (Pi.single () 1) p • Pi.single (p, a) 1 := by
    funext ⟨p, x⟩
    rw [kronMap_single, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, idM, LinearMap.id_apply, Pi.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single p]
    · by_cases hxa : x = a <;> simp [hxa]
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [h2, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
    assocLin_single]
  have h3 : kronMap idN D (Pi.single (b, (c, a)) 1) =
      ∑ c' : N.ι, ∑ x : M.ι, D (Pi.single (c, a) 1) (c', x) • Pi.single (b, (c', x)) 1 := by
    funext ⟨b', ⟨c', x⟩⟩
    rw [kronMap_single, Finset.sum_apply]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single c']
    · rw [Finset.sum_eq_single x]
      · simp only [idN, LinearMap.id_apply, Pi.single_apply]
        by_cases hbb : b' = b <;> simp [hbb]
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro d _ hdc'; simp [Ne.symm hdc']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [h3, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [map_sum, map_sum, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single a']
  · rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, assocLinInv_single]
    change coL (Pi.single () 1) (b, c) *
      (D (Pi.single (c, a) 1) (c', a') *
        kronMap evL idM (Pi.single ((b, c'), a') 1) ((), a')) = _
    rw [kronMap_single]
    have hp : (fun p : N.ι × M.ι ↦
        (Pi.single c (1 : F) : N.ι → F) p.1 * (Pi.single a (1 : F) : M.ι → F) p.2) =
        Pi.single (c, a) 1 := by
      funext ⟨x, y⟩; by_cases hx : x = c <;> by_cases hy : y = a <;> simp [hx, hy]
    rw [hp]; simp only [idM, LinearMap.id_apply, Pi.single_eq_same, mul_one]
    change coL (Pi.single () 1) (b, c) *
      (D (Pi.single (c, a) 1) (c', a') * evL (Pi.single (b, c') 1) ()) =
      coL (Pi.single () 1) (b, c) * evL (Pi.single (b, c') 1) () *
        D (Pi.single (c, a) 1) (c', a')
    ring
  · intro x _ hxa'
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, assocLinInv_single]
    change D (Pi.single (c, a) 1) (c', x) *
      kronMap evL idM (Pi.single ((b, c'), x) 1) ((), a') = 0
    rw [kronMap_single]; simp [idM, Pi.single_eq_of_ne (Ne.symm hxa')]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Naturality of `leftPartialTraceDoubleBraidHom`: it commutes with every `f : G2ModHom M M'`. -/
theorem leftPartialTraceDoubleBraidHom_natural (hv : ValidParam v) {N M M' : G2WeightMod F v}
    (evHom : G2ModHom (N.tensor N) (G2WeightMod.trivial F v))
    (coevHom : G2ModHom (G2WeightMod.trivial F v) (N.tensor N))
    (f : G2ModHom M M') :
    f.toFun ∘ₗ (leftPartialTraceDoubleBraidHom hv N M evHom coevHom).toFun =
      (leftPartialTraceDoubleBraidHom hv N M' evHom coevHom).toFun ∘ₗ f.toFun := by
  let evL : (N.ι × N.ι → F) →ₗ[F] (Unit → F) := evHom.toFun
  let coL : (Unit → F) →ₗ[F] (N.ι × N.ι → F) := coevHom.toFun
  let luM : (Unit × M.ι → F) →ₗ[F] (M.ι → F) := (g2LeftUnitorHom M).toFun
  let luM' : (Unit × M'.ι → F) →ₗ[F] (M'.ι → F) := (g2LeftUnitorHom M').toFun
  let luiM : (M.ι → F) →ₗ[F] (Unit × M.ι → F) := (g2LeftUnitorInvHom M).toFun
  let luiM' : (M'.ι → F) →ₗ[F] (Unit × M'.ι → F) := (g2LeftUnitorInvHom M').toFun
  let idU : Module.End F (Unit → F) := LinearMap.id
  let idN : Module.End F (N.ι → F) := LinearMap.id
  let idN2 : Module.End F (N.ι × N.ι → F) := LinearMap.id
  let idM : Module.End F (M.ι → F) := LinearMap.id
  let idM' : Module.End F (M'.ι → F) := LinearMap.id
  let DM : Module.End F (N.ι × M.ι → F) := g2Braiding M N ∘ₗ g2Braiding N M
  let DM' : Module.End F (N.ι × M'.ι → F) := g2Braiding M' N ∘ₗ g2Braiding N M'
  have hLU : f.toFun ∘ₗ luM = luM' ∘ₗ kronMap idU f.toFun := by
    refine linMap_ext_single fun ⟨u, a⟩ b ↦ ?_
    cases u
    change f.toFun (fun x ↦ (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)) b =
      kronMap idU f.toFun (Pi.single ((), a) 1) ((), b)
    have hfun : (fun x ↦ (Pi.single ((), a) (1 : F) : Unit × M.ι → F) ((), x)) =
        Pi.single a (1 : F) := by
      funext x; simp [Pi.single_apply]
    rw [hfun, kronMap_single]; simp [idU]
  have hLUi : kronMap idU f.toFun ∘ₗ luiM = luiM' ∘ₗ f.toFun := by
    refine linMap_ext_single fun a ⟨u, b⟩ ↦ ?_
    cases u
    change kronMap idU f.toFun
        (fun p ↦ (Pi.single a (1 : F) : M.ι → F) p.2) ((), b) = f.toFun (Pi.single a 1) b
    have hfun : (fun p : Unit × M.ι ↦ (Pi.single a (1 : F) : M.ι → F) p.2) =
        Pi.single ((), a) 1 := by
      funext ⟨u, x⟩; cases u; simp [Pi.single_apply]
    rw [hfun, kronMap_single]; simp [idU]
  have hAssocInv :
      kronMap idN2 f.toFun ∘ₗ assocLinInv =
      assocLinInv ∘ₗ kronMap idN (kronMap idN f.toFun) := by
    refine linMap_ext_single fun ⟨a, ⟨b, c⟩⟩ ⟨⟨a', b'⟩, c'⟩ ↦ ?_
    simp only [LinearMap.comp_apply, assocLinInv_single, assocLinInv_apply, kronMap_single,
      idN2, idN, LinearMap.id_apply, Pi.single_apply, Prod.mk.injEq]
    by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp [ha, hb]
  have hDB : kronMap idN f.toFun ∘ₗ DM = DM' ∘ₗ kronMap idN f.toFun := by
    calc kronMap idN f.toFun ∘ₗ (g2Braiding M N ∘ₗ g2Braiding N M)
        = (kronMap (G2ModHom.id N).toFun f.toFun ∘ₗ g2Braiding M N) ∘ₗ g2Braiding N M := by
          simp only [LinearMap.comp_assoc]; rfl
      _ = (g2Braiding M' N ∘ₗ kronMap f.toFun (G2ModHom.id N).toFun) ∘ₗ g2Braiding N M := by
          rw [g2Braiding_natural f (G2ModHom.id N)]
      _ = g2Braiding M' N ∘ₗ (kronMap f.toFun (G2ModHom.id N).toFun ∘ₗ g2Braiding N M) := by
          simp only [LinearMap.comp_assoc]
      _ = g2Braiding M' N ∘ₗ
            (g2Braiding N M' ∘ₗ kronMap (G2ModHom.id N).toFun f.toFun) := by
          rw [g2Braiding_natural (G2ModHom.id N) f]
      _ = (g2Braiding M' N ∘ₗ g2Braiding N M') ∘ₗ kronMap idN f.toFun := by
          simp only [LinearMap.comp_assoc]; rfl
  have hEv : kronMap idU f.toFun ∘ₗ kronMap evL idM =
      kronMap evL idM' ∘ₗ kronMap idN2 f.toFun := by
    rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_id]
  have hCoev : kronMap idN2 f.toFun ∘ₗ kronMap coL idM =
      kronMap coL idM' ∘ₗ kronMap idU f.toFun := by
    rw [kronMap_comp, kronMap_comp, LinearMap.id_comp, LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_id]
  have hId2 : kronMap idN idN = idN2 := kronMap_id
  have hDB' : kronMap idN (kronMap idN f.toFun) ∘ₗ kronMap idN DM =
      kronMap idN DM' ∘ₗ kronMap idN (kronMap idN f.toFun) := by
    rw [kronMap_comp, kronMap_comp, hDB]
  change f.toFun ∘ₗ luM ∘ₗ kronMap evL idM ∘ₗ assocLinInv ∘ₗ kronMap idN DM ∘ₗ
      assocLin ∘ₗ kronMap coL idM ∘ₗ luiM =
    luM' ∘ₗ kronMap evL idM' ∘ₗ assocLinInv ∘ₗ kronMap idN DM' ∘ₗ assocLin ∘ₗ
      kronMap coL idM' ∘ₗ luiM' ∘ₗ f.toFun
  calc f.toFun ∘ₗ luM ∘ₗ kronMap evL idM ∘ₗ assocLinInv ∘ₗ kronMap idN DM ∘ₗ
        assocLin ∘ₗ kronMap coL idM ∘ₗ luiM
      = (f.toFun ∘ₗ luM) ∘ₗ kronMap evL idM ∘ₗ assocLinInv ∘ₗ
          kronMap idN DM ∘ₗ assocLin ∘ₗ kronMap coL idM ∘ₗ luiM := by
        simp only [LinearMap.comp_assoc]
    _ = luM' ∘ₗ (kronMap idU f.toFun ∘ₗ kronMap evL idM) ∘ₗ assocLinInv ∘ₗ
          kronMap idN DM ∘ₗ assocLin ∘ₗ kronMap coL idM ∘ₗ luiM := by
        rw [hLU]; simp only [LinearMap.comp_assoc]
    _ = luM' ∘ₗ kronMap evL idM' ∘ₗ (kronMap idN2 f.toFun ∘ₗ assocLinInv) ∘ₗ
          kronMap idN DM ∘ₗ assocLin ∘ₗ kronMap coL idM ∘ₗ luiM := by
        rw [hEv]; simp only [LinearMap.comp_assoc]
    _ = luM' ∘ₗ kronMap evL idM' ∘ₗ assocLinInv ∘ₗ
          (kronMap idN (kronMap idN f.toFun) ∘ₗ kronMap idN DM) ∘ₗ assocLin ∘ₗ
          kronMap coL idM ∘ₗ luiM := by
        rw [hAssocInv]; simp only [LinearMap.comp_assoc]
    _ = luM' ∘ₗ kronMap evL idM' ∘ₗ assocLinInv ∘ₗ kronMap idN DM' ∘ₗ
          (kronMap idN (kronMap idN f.toFun) ∘ₗ assocLin) ∘ₗ
          kronMap coL idM ∘ₗ luiM := by
        rw [hDB']; simp only [LinearMap.comp_assoc]
    _ = luM' ∘ₗ kronMap evL idM' ∘ₗ assocLinInv ∘ₗ kronMap idN DM' ∘ₗ
          assocLin ∘ₗ (kronMap idN2 f.toFun ∘ₗ kronMap coL idM) ∘ₗ luiM := by
        rw [← assocLin_comp_kronMap, hId2]; simp only [LinearMap.comp_assoc]
    _ = luM' ∘ₗ kronMap evL idM' ∘ₗ assocLinInv ∘ₗ kronMap idN DM' ∘ₗ
          assocLin ∘ₗ kronMap coL idM' ∘ₗ (kronMap idU f.toFun ∘ₗ luiM) := by
        rw [hCoev]; simp only [LinearMap.comp_assoc]
    _ = _ := by rw [hLUi]

end StructuralHoms

/-! ### 2. Fundamental Self-Duality `(g2FundEv, g2FundCoev)` -/

section FundDuality

variable {F : Type*} [Field F]

/-- Self-duality evaluation functional `ev : V ⊗ V → F` on $V(\omega_1)$. -/
def g2FundEv (v : Fˣ) : (Fin 7 × Fin 7 → F) →ₗ[F] F where
  toFun u := ∑ a : Fin 7, g2FundEvCoeff v a * u (a, g2FundRev a)
  map_add' u₁ u₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring

@[simp] lemma g2FundEv_single (v : Fˣ) (a b : Fin 7) :
    g2FundEv v (Pi.single (a, b) (1 : F)) =
      if b = g2FundRev a then g2FundEvCoeff v a else 0 := by
  change ∑ c : Fin 7, g2FundEvCoeff v c *
    (Pi.single (a, b) (1 : F) : Fin 7 × Fin 7 → F) (c, g2FundRev c) = _
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_apply, Prod.mk.injEq, true_and]
    by_cases h : b = g2FundRev a <;> simp [h, eq_comm]
  · intro c _ hca; simp [hca]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Evaluation as a linear map `(Fin 7 × Fin 7 → F) →ₗ[F] (Unit → F)`. -/
def g2FundEvLin (v : Fˣ) : (Fin 7 × Fin 7 → F) →ₗ[F] (Unit → F) where
  toFun u _ := g2FundEv v u
  map_add' u₁ u₂ := by funext _; simp
  map_smul' c u := by funext _; simp

@[simp] lemma g2FundEvLin_apply (v : Fˣ) (u : Fin 7 × Fin 7 → F) (x : Unit) :
    g2FundEvLin v u x = g2FundEv v u := rfl

/-- Self-duality coevaluation vector `coev ∈ V ⊗ V` on $V(\omega_1)$. -/
def g2FundCoev (v : Fˣ) : Fin 7 × Fin 7 → F :=
  fun p ↦ if p.2 = g2FundRev p.1 then g2FundCoevCoeff v p.1 else 0

@[simp] lemma g2FundCoev_apply (v : Fˣ) (a b : Fin 7) :
    g2FundCoev v (a, b) = if b = g2FundRev a then g2FundCoevCoeff v a else 0 := rfl

/-- Coevaluation as a linear map `(Unit → F) →ₗ[F] (Fin 7 × Fin 7 → F)`. -/
def g2FundCoevLin (v : Fˣ) : (Unit → F) →ₗ[F] (Fin 7 × Fin 7 → F) where
  toFun x := x () • g2FundCoev v
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [smul_smul]

@[simp] lemma g2FundCoevLin_single (v : Fˣ) :
    g2FundCoevLin v (Pi.single () 1) = g2FundCoev v := by
  change (Pi.single () (1 : F) : Unit → F) () • g2FundCoev v = g2FundCoev v; simp

private lemma one_add_v_neg2_ne_zero {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    (1 : F) + (v : F) ^ (-2 : ℤ) ≠ 0 := by
  intro h; apply hv2
  have hmul := congrArg ((v : F) ^ 2 * ·) h
  simp only [mul_add, mul_one, zpow_neg, zpow_ofNat,
    mul_inv_cancel₀ (pow_ne_zero 2 v.ne_zero), mul_zero] at hmul
  linear_combination hmul

/-- Key weight-shift identity `coev[a] * ev[a] = v^{2 ⟨ρ, wt (rev a)⟩_3}`. -/
lemma g2FundCoevCoeff_mul_evCoeff {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a : Fin 7) :
    g2FundCoevCoeff v a * g2FundEvCoeff v a =
      (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2FundWt (g2FundRev a))) := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have h12 : (1 : F) + ((v : F) ^ 2)⁻¹ ≠ 0 := by
    simpa [zpow_neg, zpow_ofNat] using one_add_v_neg2_ne_zero hv2
  fin_cases a <;>
    simp only [g2FundCoevCoeff_def, g2FundEvCoeff_def, g2FundRev_def, g2FundWt_def,
      g2WeightForm3_eq, zpow_neg, zpow_ofNat, neg_mul_neg] <;>
    norm_num <;> field_simp

private lemma g2FundRev_invol (a : Fin 7) : g2FundRev (g2FundRev a) = a := by
  fin_cases a <;> rfl

private lemma g2FundWt_rev_add (a : Fin 7) : g2FundWt a + g2FundWt (g2FundRev a) = (0, 0) := by
  fin_cases a <;> simp [g2FundRev_def, g2FundWt_def]

/-- `g2FundEvLin v` is a $U_v(\mathfrak{g}_2)$-module homomorphism `V ⊗ V → 1`. -/
def g2FundEvHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2ModHom ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) (G2WeightMod.trivial F v) where
  toFun := g2FundEvLin v
  map_wt := fun (p : Fin 7 × Fin 7) (u : Unit) h ↦ by
    rcases p with ⟨a, b⟩; cases u
    change g2FundEv v (Pi.single (a, b) 1) ≠ 0 at h
    rw [g2FundEv_single] at h
    have hba : b = g2FundRev a := by by_contra hne; simp [hne] at h
    subst hba; exact (g2FundWt_rev_add a).symm
  map_E i := by
    have hv0 : (v : F) ≠ 0 := v.ne_zero
    let id7 : Module.End F (Fin 7 → F) := LinearMap.id
    let k0 : Module.End F (Fin 7 → F) := (g2FundMod v hv hv2).opK i
    have hk0 : k0 = diagEnd (fun a : Fin 7 ↦
        (v : F) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i)) :=
      G2WeightMod.opK_eq_diag (g2FundMod v hv hv2) i
    refine linMap_ext_single fun (p : Fin 7 × Fin 7) (u : Unit) ↦ ?_
    rcases p with ⟨a, b⟩; cases u
    change g2FundEv v ((kronMap (g2FundActE v i) id7 +
        kronMap k0 (g2FundActE v i)) (Pi.single (a, b) 1)) = 0
    rw [LinearMap.add_apply, map_add]
    change ∑ c : Fin 7, g2FundEvCoeff v c *
        (kronMap (g2FundActE v i) id7 (Pi.single (a, b) 1) (c, g2FundRev c)) +
      ∑ c : Fin 7, g2FundEvCoeff v c *
        (kronMap k0 (g2FundActE v i) (Pi.single (a, b) 1) (c, g2FundRev c)) = 0
    simp only [kronMap_single, id7, LinearMap.id_apply, hk0, diagEnd_apply]
    rw [Finset.sum_eq_single (g2FundRev b)
      (fun c _ hne ↦ by
        have h' : g2FundRev c ≠ b := fun h ↦ hne (by rw [← h, g2FundRev_invol])
        rw [Pi.single_eq_of_ne h', mul_zero, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single a
      (fun c _ hne ↦ by rw [Pi.single_eq_of_ne hne, mul_zero, zero_mul, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [g2FundRev_invol, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
    by_cases hwt : g2FundWt a + g2FundWt b + g2SimpleRoot i = (0, 0)
    · fin_cases i
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_zero] at hwt <;>
          simp only [g2FundActE_single_vec, g2FundEvCoeff_def, g2FundRev_def, g2FundWt_def,
            g2Q2_def, g2WeightForm3_eq, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
            Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_one] at hwt <;>
          simp only [g2FundActE_single_vec, g2FundEvCoeff_def, g2FundRev_def, g2FundWt_def,
            g2WeightForm3_eq, Pi.single_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
            Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
    · have h1 : g2FundActE v i (Pi.single a 1) (g2FundRev b) = 0 := by
        by_contra hne
        have hw := g2FundActE_wt v i (g2FundRev b) a hne
        have hrb := g2FundWt_rev_add b
        rw [Prod.ext_iff] at hw hrb; simp only [Prod.fst_add, Prod.snd_add] at hw hrb
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      have h2 : g2FundActE v i (Pi.single b 1) (g2FundRev a) = 0 := by
        by_contra hne
        have hw := g2FundActE_wt v i (g2FundRev a) b hne
        have hra := g2FundWt_rev_add a
        rw [Prod.ext_iff] at hw hra; simp only [Prod.fst_add, Prod.snd_add] at hw hra
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      rw [h1, h2]; simp
  map_F i := by
    have hv0 : (v : F) ≠ 0 := v.ne_zero
    let id7 : Module.End F (Fin 7 → F) := LinearMap.id
    let k0i : Module.End F (Fin 7 → F) := (g2FundMod v hv hv2).opKInv i
    have hk0i : k0i = diagEnd (fun a : Fin 7 ↦
        (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2SimpleRoot i))) :=
      G2WeightMod.opKInv_eq_diag (g2FundMod v hv hv2) i
    refine linMap_ext_single fun (p : Fin 7 × Fin 7) (u : Unit) ↦ ?_
    rcases p with ⟨a, b⟩; cases u
    change g2FundEv v ((kronMap (g2FundActF v i) k0i +
        kronMap id7 (g2FundActF v i)) (Pi.single (a, b) 1)) = 0
    rw [LinearMap.add_apply, map_add]
    change ∑ c : Fin 7, g2FundEvCoeff v c *
        (kronMap (g2FundActF v i) k0i (Pi.single (a, b) 1) (c, g2FundRev c)) +
      ∑ c : Fin 7, g2FundEvCoeff v c *
        (kronMap id7 (g2FundActF v i) (Pi.single (a, b) 1) (c, g2FundRev c)) = 0
    simp only [kronMap_single, id7, LinearMap.id_apply, hk0i, diagEnd_apply]
    rw [Finset.sum_eq_single (g2FundRev b)
      (fun c _ hne ↦ by
        have h' : g2FundRev c ≠ b := fun h ↦ hne (by rw [← h, g2FundRev_invol])
        rw [Pi.single_eq_of_ne h', mul_zero, mul_zero, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single a
      (fun c _ hne ↦ by rw [Pi.single_eq_of_ne hne, zero_mul, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [g2FundRev_invol, Pi.single_eq_same, Pi.single_eq_same, mul_one, one_mul]
    by_cases hwt : g2FundWt a + g2FundWt b = g2SimpleRoot i
    · fin_cases i
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_zero] at hwt <;>
          simp only [g2FundActF_single_vec, g2FundEvCoeff_def, g2FundRev_def, g2FundWt_def,
            g2Q2_def, g2WeightForm3_eq, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
            Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_one] at hwt <;>
          simp only [g2FundActF_single_vec, g2FundEvCoeff_def, g2FundRev_def, g2FundWt_def,
            g2WeightForm3_eq, Pi.single_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
            Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
    · have h1 : g2FundActF v i (Pi.single a 1) (g2FundRev b) = 0 := by
        by_contra hne
        have hw := g2FundActF_wt v i (g2FundRev b) a hne
        have hrb := g2FundWt_rev_add b
        rw [Prod.ext_iff] at hw hrb
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hw hrb
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      have h2 : g2FundActF v i (Pi.single b 1) (g2FundRev a) = 0 := by
        by_contra hne
        have hw := g2FundActF_wt v i (g2FundRev a) b hne
        have hra := g2FundWt_rev_add a
        rw [Prod.ext_iff] at hw hra
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hw hra
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      rw [h1, h2]; simp

private lemma g2FundCoev_eq_sum (v : Fˣ) :
    g2FundCoev v = ∑ c : Fin 7, g2FundCoevCoeff v c • Pi.single (c, g2FundRev c) (1 : F) := by
  funext ⟨x, y⟩
  rw [g2FundCoev_apply, Finset.sum_apply, Finset.sum_eq_single x]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq, true_and]
    by_cases h : y = g2FundRev x <;> simp [h]
  · intro c _ hcx; simp [hcx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- `g2FundCoevLin v` is a $U_v(\mathfrak{g}_2)$-module homomorphism `1 → V ⊗ V`. -/
def g2FundCoevHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2ModHom (G2WeightMod.trivial F v) ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) where
  toFun := g2FundCoevLin v
  map_wt := fun (u : Unit) (p : Fin 7 × Fin 7) h ↦ by
    cases u; rcases p with ⟨a, b⟩
    change g2FundCoevLin v (Pi.single () 1) (a, b) ≠ 0 at h
    rw [g2FundCoevLin_single, g2FundCoev_apply] at h
    have hba : b = g2FundRev a := by by_contra hne; simp [hne] at h
    subst hba; exact g2FundWt_rev_add a
  map_E i := by
    have hv0 : (v : F) ≠ 0 := v.ne_zero
    have h12 : (1 : F) + ((v : F) ^ 2)⁻¹ ≠ 0 := by
      simpa [zpow_neg, zpow_ofNat] using one_add_v_neg2_ne_zero hv2
    let id7 : Module.End F (Fin 7 → F) := LinearMap.id
    let k0 : Module.End F (Fin 7 → F) := (g2FundMod v hv hv2).opK i
    have hk0 : k0 = diagEnd (fun a : Fin 7 ↦
        (v : F) ^ g2WeightForm3 (g2FundWt a) (g2SimpleRoot i)) :=
      G2WeightMod.opK_eq_diag (g2FundMod v hv hv2) i
    refine linMap_ext_single fun (u : Unit) (p : Fin 7 × Fin 7) ↦ ?_
    cases u; rcases p with ⟨a, b⟩
    change g2FundCoevLin v (0 : Unit → F) (a, b) = (kronMap (g2FundActE v i) id7 +
        kronMap k0 (g2FundActE v i)) (g2FundCoevLin v (Pi.single () 1)) (a, b)
    rw [map_zero, Pi.zero_apply, g2FundCoevLin_single, g2FundCoev_eq_sum v, map_sum,
      Finset.sum_apply, eq_comm]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.add_apply,
      Pi.add_apply, kronMap_single, id7, LinearMap.id_apply, hk0, diagEnd_apply, mul_add]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (g2FundRev b)
      (fun c _ hne ↦ by
        have h' : b ≠ g2FundRev c := fun h ↦ hne (by rw [h, g2FundRev_invol])
        rw [Pi.single_eq_of_ne h', mul_zero, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single a
      (fun c _ hne ↦ by rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero, zero_mul, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [g2FundRev_invol, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
    by_cases hwt : g2FundWt a + g2FundWt b = g2SimpleRoot i
    · fin_cases i
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_zero] at hwt <;>
          simp only [g2FundActE_single_vec, g2FundCoevCoeff_def, g2FundRev_def, g2FundWt_def,
            g2Q2_def, g2WeightForm3_eq, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
            Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_one] at hwt <;>
          simp only [g2FundActE_single_vec, g2FundCoevCoeff_def, g2FundRev_def, g2FundWt_def,
            g2WeightForm3_eq, Pi.single_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
            Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
    · have h1 : g2FundActE v i (Pi.single (g2FundRev b) 1) a = 0 := by
        by_contra hne
        have hw := g2FundActE_wt v i a (g2FundRev b) hne
        have hrb := g2FundWt_rev_add b
        rw [Prod.ext_iff] at hw hrb; simp only [Prod.fst_add, Prod.snd_add] at hw hrb
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      have h2 : g2FundActE v i (Pi.single (g2FundRev a) 1) b = 0 := by
        by_contra hne
        have hw := g2FundActE_wt v i b (g2FundRev a) hne
        have hra := g2FundWt_rev_add a
        rw [Prod.ext_iff] at hw hra; simp only [Prod.fst_add, Prod.snd_add] at hw hra
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      rw [h1, h2]; simp
  map_F i := by
    have hv0 : (v : F) ≠ 0 := v.ne_zero
    have h12 : (1 : F) + ((v : F) ^ 2)⁻¹ ≠ 0 := by
      simpa [zpow_neg, zpow_ofNat] using one_add_v_neg2_ne_zero hv2
    let id7 : Module.End F (Fin 7 → F) := LinearMap.id
    let k0i : Module.End F (Fin 7 → F) := (g2FundMod v hv hv2).opKInv i
    have hk0i : k0i = diagEnd (fun a : Fin 7 ↦
        (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2SimpleRoot i))) :=
      G2WeightMod.opKInv_eq_diag (g2FundMod v hv hv2) i
    refine linMap_ext_single fun (u : Unit) (p : Fin 7 × Fin 7) ↦ ?_
    cases u; rcases p with ⟨a, b⟩
    change g2FundCoevLin v (0 : Unit → F) (a, b) = (kronMap (g2FundActF v i) k0i +
        kronMap id7 (g2FundActF v i)) (g2FundCoevLin v (Pi.single () 1)) (a, b)
    rw [map_zero, Pi.zero_apply, g2FundCoevLin_single, g2FundCoev_eq_sum v, map_sum,
      Finset.sum_apply, eq_comm]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.add_apply,
      Pi.add_apply, kronMap_single, id7, LinearMap.id_apply, hk0i, diagEnd_apply, mul_add]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (g2FundRev b)
      (fun c _ hne ↦ by
        have h' : b ≠ g2FundRev c := fun h ↦ hne (by rw [h, g2FundRev_invol])
        rw [Pi.single_eq_of_ne h', mul_zero, mul_zero, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single a
      (fun c _ hne ↦ by rw [Pi.single_eq_of_ne (Ne.symm hne), zero_mul, mul_zero])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [g2FundRev_invol, Pi.single_eq_same, Pi.single_eq_same, mul_one, one_mul]
    by_cases hwt : g2FundWt a + g2FundWt b + g2SimpleRoot i = (0, 0)
    · fin_cases i
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_zero] at hwt <;>
          simp only [g2FundActF_single_vec, g2FundCoevCoeff_def, g2FundRev_def, g2FundWt_def,
            g2Q2_def, g2WeightForm3_eq, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
            Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
      · fin_cases a <;> fin_cases b <;>
          simp [g2FundWt_def, g2SimpleRoot_one] at hwt <;>
          simp only [g2FundActF_single_vec, g2FundCoevCoeff_def, g2FundRev_def, g2FundWt_def,
            g2WeightForm3_eq, Pi.single_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
            Nat.reduceMod, zpow_neg, zpow_ofNat] <;>
          norm_num <;> field_simp <;> ring
    · have h1 : g2FundActF v i (Pi.single (g2FundRev b) 1) a = 0 := by
        by_contra hne
        have hw := g2FundActF_wt v i a (g2FundRev b) hne
        have hrb := g2FundWt_rev_add b
        rw [Prod.ext_iff] at hw hrb
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hw hrb
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      have h2 : g2FundActF v i (Pi.single (g2FundRev a) 1) b = 0 := by
        by_contra hne
        have hw := g2FundActF_wt v i b (g2FundRev a) hne
        have hra := g2FundWt_rev_add a
        rw [Prod.ext_iff] at hw hra
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hw hra
        exact hwt (Prod.ext (by simp; omega) (by simp; omega))
      rw [h1, h2]; simp

/-- Left snake equation `(ev ⊗ id) ∘ (id ⊗ coev) = id_V` on $V(\omega_1)$. -/
theorem g2Fund_snake_left {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a c : Fin 7) :
    ∑ b : Fin 7, g2FundEv v (Pi.single (a, b) 1) * g2FundCoev v (b, c) =
      if c = a then 1 else 0 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have h12 : (1 : F) + ((v : F) ^ 2)⁻¹ ≠ 0 := by
    simpa [zpow_neg, zpow_ofNat] using one_add_v_neg2_ne_zero hv2
  rw [Finset.sum_eq_single (g2FundRev a)
    (fun b _ hne ↦ by simp [g2FundEv_single, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [g2FundEv_single, g2FundCoev_apply, g2FundRev_invol, ↓reduceIte]
  split_ifs with h
  · fin_cases a <;>
      simp only [g2FundEvCoeff_def, g2FundCoevCoeff_def, g2FundRev_def,
        zpow_neg, zpow_ofNat, neg_mul_neg] <;>
      norm_num; field_simp
  · rw [mul_zero]

/-- Right snake equation `(id ⊗ ev) ∘ (coev ⊗ id) = id_V` on $V(\omega_1)$. -/
theorem g2Fund_snake_right {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) (a c : Fin 7) :
    ∑ b : Fin 7, g2FundCoev v (a, b) * g2FundEv v (Pi.single (b, c) 1) =
      if c = a then 1 else 0 := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have h12 : (1 : F) + ((v : F) ^ 2)⁻¹ ≠ 0 := by
    simpa [zpow_neg, zpow_ofNat] using one_add_v_neg2_ne_zero hv2
  rw [Finset.sum_eq_single (g2FundRev a)
    (fun b _ hne ↦ by simp [g2FundCoev_apply, hne])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp only [g2FundCoev_apply, g2FundEv_single, g2FundRev_invol, ↓reduceIte]
  split_ifs with h
  · fin_cases a <;>
      simp only [g2FundEvCoeff_def, g2FundCoevCoeff_def, g2FundRev_def,
        zpow_neg, zpow_ofNat, neg_mul_neg] <;>
      norm_num; field_simp
  · rw [mul_zero]

/-- Quantum dimension of $V(\omega_1)$: `ev(coev) = g2Char1 v (0, 0)`. -/
theorem g2FundEv_g2FundCoev {v : Fˣ} (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    g2FundEv v (g2FundCoev v) = g2Char1 (v : F) (0, 0) := by
  change ∑ a : Fin 7, g2FundEvCoeff v a * g2FundCoev v (a, g2FundRev a) = _
  simp only [g2FundCoev_apply, ↓reduceIte, mul_comm (g2FundEvCoeff v _),
    g2FundCoevCoeff_mul_evCoeff hv2]
  rw [Fin.sum_univ_seven, g2Char1_def]
  simp only [g2FundRev_def, g2FundWt_def, g2WeightForm3_eq,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  norm_num; ring

/-- Braiding eigenvalue on `g2FundEv`: `ev ∘ β_{V, V} = v⁻¹² • ev`. -/
theorem g2FundEv_comp_braiding {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    g2FundEv v ∘ₗ g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2) =
      (v : F) ^ (-12 : ℤ) • g2FundEv v := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have hB := g2Braiding_fund_hasBlockMats hv hv2
  let R : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  change g2FundEv v ∘ₗ R = (v : F) ^ (-12 : ℤ) • g2FundEv v
  refine LinearMap.ext fun u ↦ ?_
  have hexp : u = ∑ p : Fin 7 × Fin 7, u p • Pi.single p 1 := by
    funext p; simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  change ∑ a : Fin 7, g2FundEvCoeff v a * R (Pi.single p 1) (a, g2FundRev a) =
    (v : F) ^ (-12 : ℤ) * g2FundEv v (Pi.single p 1)
  by_cases h0 : g2FundProdWt p = (0, 0)
  · rcases p with ⟨c, d⟩
    have hdc : d = g2FundRev c := by
      fin_cases c <;> fin_cases d <;>
        simp [g2FundProdWt_def, g2FundWt_def, g2FundRev_def] at h0 ⊢
    subst hdc
    have hidx (a : Fin 7) : (a, g2FundRev a) = g2B7Idx a := by
      fin_cases a <;> simp [g2FundRev_def, g2B7Idx_def]
    rw [g2FundEv_single]
    simp only [↓reduceIte, hidx, R, hB.b7]
    rw [Fin.sum_univ_seven]
    fin_cases c <;>
      simp only [g2FundEvCoeff_def, g2Mat7Entry_def, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        zpow_neg, zpow_ofNat] <;>
      field_simp <;> ring
  · have hzero (a : Fin 7) : R (Pi.single p 1) (a, g2FundRev a) = 0 := by
      refine hB.wt p (a, g2FundRev a) ?_
      have hwa : g2FundProdWt (a, g2FundRev a) = (0, 0) := by
        fin_cases a <;> simp [g2FundProdWt_def, g2FundWt_def, g2FundRev_def]
      rw [hwa]; exact h0
    have hev0 : g2FundEv v (Pi.single p 1) = 0 := by
      rcases p with ⟨c, d⟩
      rw [g2FundEv_single, ite_eq_right_iff]
      intro h; exfalso; apply h0; subst h
      fin_cases c <;> simp [g2FundProdWt_def, g2FundWt_def, g2FundRev_def]
    simp [hzero, hev0]

/-- Braiding eigenvalue on `g2FundCoev`: `β_{V, V}(coev) = v⁻¹² • coev`. -/
theorem g2Braiding_g2FundCoev {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2) (g2FundCoev v) =
      (v : F) ^ (-12 : ℤ) • g2FundCoev v := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  have h12 : (1 : F) + ((v : F) ^ 2)⁻¹ ≠ 0 := by
    simpa [zpow_neg, zpow_ofNat] using one_add_v_neg2_ne_zero hv2
  have hB := g2Braiding_fund_hasBlockMats hv hv2
  have hexp : g2FundCoev v =
      ∑ c : Fin 7, g2FundCoevCoeff v c • Pi.single (g2B7Idx c) (1 : F) := by
    rw [g2FundCoev_eq_sum v]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hidx : (c, g2FundRev c) = g2B7Idx c := by fin_cases c <;> simp [g2FundRev_def, g2B7Idx_def]
    rw [hidx]
  let R : Module.End F (Fin 7 × Fin 7 → F) :=
    g2Braiding (g2FundMod v hv hv2) (g2FundMod v hv hv2)
  change R (g2FundCoev v) = (v : F) ^ (-12 : ℤ) • g2FundCoev v
  funext q
  rw [Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hexp]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : g2FundProdWt q = (0, 0)
  · rcases q with ⟨a, b⟩
    have hba : b = g2FundRev a := by
      fin_cases a <;> fin_cases b <;>
        simp [g2FundProdWt_def, g2FundWt_def, g2FundRev_def] at h0 ⊢
    subst hba
    have hidx : (a, g2FundRev a) = g2B7Idx a := by
      fin_cases a <;> simp [g2FundRev_def, g2B7Idx_def]
    rw [g2FundCoev_apply, hidx]
    simp_rw [R, hB.b7]
    rw [Fin.sum_univ_seven]
    simp only [↓reduceIte]
    fin_cases a <;>
      simp only [g2FundCoevCoeff_def, g2Mat7Entry_def, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
        zpow_neg, zpow_ofNat] <;>
      field_simp <;> ring
  · have hzero (c : Fin 7) : R (Pi.single (g2B7Idx c) 1) q = 0 := by
      refine hB.wt (g2B7Idx c) q ?_
      have hwc : g2FundProdWt (g2B7Idx c) = (0, 0) := by
        fin_cases c <;> simp [g2FundProdWt_def, g2FundWt_def, g2B7Idx_def]
      rw [hwc]; exact Ne.symm h0
    have hco0 : g2FundCoev v q = 0 := by
      rcases q with ⟨a, b⟩
      rw [g2FundCoev_apply, ite_eq_right_iff]
      intro h; exfalso; apply h0; subst h
      fin_cases a <;> simp [g2FundProdWt_def, g2FundWt_def, g2FundRev_def]
    simp [hzero, hco0]

/-- `g2FundEvLin v` has all matrix entries in $\mathbb{Z}[v, v^{-1}]$. -/
theorem g2FundEvLin_laurent (v : Fˣ) : IsLaurentMap v (g2FundEvLin v) := by
  intro ⟨a, b⟩ ()
  rw [g2FundEvLin_apply, g2FundEv_single]
  split_ifs
  · have hz (n : ℤ) : (v : F) ^ n ∈ laurentSubring v := mem_laurentSubring_zpow v n
    have hp (n : ℕ) : (v : F) ^ n ∈ laurentSubring v := by simpa [zpow_natCast] using hz n
    fin_cases a
    · exact hz (-5)
    · exact (laurentSubring v).neg_mem (hz (-4))
    · exact hz (-1)
    · exact (laurentSubring v).neg_mem
        ((laurentSubring v).add_mem (laurentSubring v).one_mem (hz (-2)))
    · exact mem_laurentSubring_v v
    · exact (laurentSubring v).neg_mem (hp 4)
    · exact hp 5
  · exact (laurentSubring v).zero_mem

/-- Specialization of `g2FundEvLin v` along any ring hom `φ : R →+* F'` with `v ↦ v'`. -/
theorem mapMat_g2FundEvLin {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    mapMat φ (g2FundEvLin v)
        ((g2FundEvLin_laurent v).of_le (laurentSubring_le_of_mem hvR hvInvR)) =
      g2FundEvLin v' := by
  let hEvR : HasMatEntries R (g2FundEvLin v) :=
    (g2FundEvLin_laurent v).of_le (laurentSubring_le_of_mem hvR hvInvR)
  refine mapMat_eq_of_entries φ (g2FundEvLin v) hEvR (g2FundEvLin v') fun ⟨a, b⟩ () ↦ ?_
  rw [g2FundEvLin_apply, g2FundEv_single]
  by_cases hba : b = g2FundRev a
  · subst hba
    simp only [↓reduceIte]
    have hmem : g2FundEvCoeff v a ∈ R := by
      have := hEvR (a, g2FundRev a) ()
      simpa [g2FundEvLin_apply, g2FundEv_single] using this
    have heq :
        (⟨g2FundEvLin v (Pi.single (a, g2FundRev a) 1) (), hEvR (a, g2FundRev a) ()⟩ : R) =
          ⟨g2FundEvCoeff v a, hmem⟩ :=
      Subtype.ext (by simp [g2FundEvLin_apply, g2FundEv_single])
    rw [heq]
    have hz (n : ℤ) := map_zpow_of_map_v φ hvR hvInvR hφ n
    fin_cases a <;> dsimp only
    · exact (hz (-5)).symm
    · rw [show (⟨g2FundEvCoeff v _, hmem⟩ : R) =
          -⟨(v : F) ^ (-4 : ℤ), laurentSubring_le_of_mem hvR hvInvR
            (mem_laurentSubring_zpow v (-4))⟩ from Subtype.ext rfl, map_neg, hz (-4)]; rfl
    · exact (hz (-1)).symm
    · rw [show (⟨g2FundEvCoeff v _, hmem⟩ : R) =
          -(1 + ⟨(v : F) ^ (-2 : ℤ), laurentSubring_le_of_mem hvR hvInvR
            (mem_laurentSubring_zpow v (-2))⟩) from Subtype.ext rfl,
        map_neg, map_add, map_one, hz (-2)]; rfl
    · rw [show (⟨g2FundEvCoeff v _, hmem⟩ : R) = ⟨(v : F), hvR⟩ from Subtype.ext rfl, hφ]
      rfl
    · rw [show (⟨g2FundEvCoeff v _, hmem⟩ : R) =
          -(⟨(v : F), hvR⟩ ^ 4) from Subtype.ext rfl, map_neg, map_pow, hφ]; rfl
    · rw [show (⟨g2FundEvCoeff v _, hmem⟩ : R) = ⟨(v : F), hvR⟩ ^ 5 from Subtype.ext rfl,
        map_pow, hφ]; rfl
  · simp only [hba, ↓reduceIte]
    have h0 : (⟨g2FundEvLin v (Pi.single (a, b) 1) (), hEvR (a, b) ()⟩ : R) = 0 :=
      Subtype.ext (by simp [g2FundEvLin_apply, g2FundEv_single, hba])
    rw [h0, map_zero]

/-- `g2FundCoevLin v` has all matrix entries in any subring `R` containing `v`, `v⁻¹`, and
`((v : F) ^ 2 + 1)⁻¹`. -/
theorem g2FundCoevLin_hasMatEntries {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) :
    HasMatEntries R (g2FundCoevLin v) := by
  intro () ⟨a, b⟩
  rw [g2FundCoevLin_single, g2FundCoev_apply]
  split_ifs
  · have hle := laurentSubring_le_of_mem hvR hvInvR
    have hz (n : ℤ) : (v : F) ^ n ∈ R := hle (mem_laurentSubring_zpow v n)
    have hp (n : ℕ) : (v : F) ^ n ∈ R := by simpa [zpow_natCast] using hz n
    have h3 : -((1 + (v : F) ^ (-2 : ℤ))⁻¹) ∈ R := by
      have hv0 : (v : F) ≠ 0 := v.ne_zero
      have heq : (1 + (v : F) ^ (-2 : ℤ))⁻¹ = (v : F) ^ 2 * ((v : F) ^ 2 + 1)⁻¹ := by
        rw [zpow_neg, zpow_ofNat]
        have hsum : 1 + ((v : F) ^ 2)⁻¹ = ((v : F) ^ 2 + 1) * ((v : F) ^ 2)⁻¹ := by field_simp
        rw [hsum, mul_inv, inv_inv, mul_comm]
      rw [heq]; exact R.neg_mem (R.mul_mem (hp 2) hv2InvR)
    fin_cases a
    · exact hz (-5)
    · exact R.neg_mem (hz (-4))
    · exact hz (-1)
    · exact h3
    · exact hvR
    · exact R.neg_mem (hp 4)
    · exact hp 5
  · exact R.zero_mem

/-- Specialization of `g2FundCoevLin v` along any ring hom `φ : R →+* F'` with `v ↦ v'`. -/
theorem mapMat_g2FundCoevLin {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) :
    mapMat φ (g2FundCoevLin v) (g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR) =
      g2FundCoevLin v' := by
  let hCoR : HasMatEntries R (g2FundCoevLin v) := g2FundCoevLin_hasMatEntries hvR hvInvR hv2InvR
  refine mapMat_eq_of_entries φ (g2FundCoevLin v) hCoR (g2FundCoevLin v') fun () ⟨a, b⟩ ↦ ?_
  rw [g2FundCoevLin_single, g2FundCoev_apply]
  by_cases hba : b = g2FundRev a
  · subst hba
    simp only [↓reduceIte]
    have hmem : g2FundCoevCoeff v a ∈ R := by
      have := hCoR () (a, g2FundRev a)
      simpa [g2FundCoevLin_single, g2FundCoev_apply] using this
    have heq :
        (⟨g2FundCoevLin v (Pi.single () 1) (a, g2FundRev a), hCoR () (a, g2FundRev a)⟩ : R) =
          ⟨g2FundCoevCoeff v a, hmem⟩ :=
      Subtype.ext (by simp [g2FundCoevLin_single, g2FundCoev_apply])
    rw [heq]
    have hz (n : ℤ) := map_zpow_of_map_v φ hvR hvInvR hφ n
    fin_cases a <;> dsimp only
    · exact (hz (-5)).symm
    · rw [show (⟨g2FundCoevCoeff v _, hmem⟩ : R) =
          -⟨(v : F) ^ (-4 : ℤ), laurentSubring_le_of_mem hvR hvInvR
            (mem_laurentSubring_zpow v (-4))⟩ from Subtype.ext rfl, map_neg, hz (-4)]; rfl
    · exact (hz (-1)).symm
    · have hv2R : (v : F) ^ 2 + 1 ∈ R := R.add_mem (R.pow_mem hvR 2) R.one_mem
      have hφv2 : φ ⟨(v : F) ^ 2 + 1, hv2R⟩ = (v' : F') ^ 2 + 1 := by
        have : (⟨(v : F) ^ 2 + 1, hv2R⟩ : R) = ⟨(v : F), hvR⟩ ^ 2 + 1 := Subtype.ext rfl
        rw [this, map_add, map_pow, map_one, hφ]
      have hv2ne : (v : F) ^ 2 + 1 ≠ 0 := by
        intro h0
        have h1 : φ ⟨(v : F) ^ 2 + 1, hv2R⟩ = 0 := by
          have : (⟨(v : F) ^ 2 + 1, hv2R⟩ : R) = 0 := Subtype.ext h0
          rw [this, map_zero]
        rw [hφv2] at h1; exact hv2' h1
      have hφv2Inv : φ ⟨((v : F) ^ 2 + 1)⁻¹, hv2InvR⟩ = ((v' : F') ^ 2 + 1)⁻¹ := by
        have hmul :
            φ ⟨(v : F) ^ 2 + 1, hv2R⟩ * φ ⟨((v : F) ^ 2 + 1)⁻¹, hv2InvR⟩ = 1 := by
          have h1 : (⟨(v : F) ^ 2 + 1, hv2R⟩ : R) * ⟨((v : F) ^ 2 + 1)⁻¹, hv2InvR⟩ = 1 :=
            Subtype.ext (mul_inv_cancel₀ hv2ne)
          rw [← map_mul, h1, map_one]
        rw [hφv2] at hmul; exact eq_inv_of_mul_eq_one_right hmul
      have hval : (⟨g2FundCoevCoeff v _, hmem⟩ : R) =
          -(⟨(v : F), hvR⟩ ^ 2 * ⟨((v : F) ^ 2 + 1)⁻¹, hv2InvR⟩) := by
        apply Subtype.ext
        change -((1 + (v : F) ^ (-2 : ℤ))⁻¹) = -((v : F) ^ 2 * ((v : F) ^ 2 + 1)⁻¹)
        have hv0 : (v : F) ≠ 0 := v.ne_zero
        congr 1; rw [zpow_neg, zpow_ofNat]
        have hsum : 1 + ((v : F) ^ 2)⁻¹ = ((v : F) ^ 2 + 1) * ((v : F) ^ 2)⁻¹ := by field_simp
        rw [hsum, mul_inv, inv_inv, mul_comm]
      rw [hval, map_neg, map_mul, map_pow, hφ, hφv2Inv]
      change -((1 + (v' : F') ^ (-2 : ℤ))⁻¹) = -((v' : F') ^ 2 * ((v' : F') ^ 2 + 1)⁻¹)
      have hv0' : (v' : F') ≠ 0 := v'.ne_zero
      congr 1; rw [zpow_neg, zpow_ofNat]
      have hsum : 1 + ((v' : F') ^ 2)⁻¹ = ((v' : F') ^ 2 + 1) * ((v' : F') ^ 2)⁻¹ := by
        field_simp
      rw [hsum, mul_inv, inv_inv, mul_comm]
    · rw [show (⟨g2FundCoevCoeff v _, hmem⟩ : R) =
          ⟨(v : F), hvR⟩ from Subtype.ext rfl, hφ]; rfl
    · rw [show (⟨g2FundCoevCoeff v _, hmem⟩ : R) =
          -(⟨(v : F), hvR⟩ ^ 4) from Subtype.ext rfl, map_neg, map_pow, hφ]; rfl
    · rw [show (⟨g2FundCoevCoeff v _, hmem⟩ : R) = ⟨(v : F), hvR⟩ ^ 5 from Subtype.ext rfl,
        map_pow, hφ]; rfl
  · simp only [hba, ↓reduceIte]
    have h0 : (⟨g2FundCoevLin v (Pi.single () 1) (a, b), hCoR () (a, b)⟩ : R) = 0 :=
      Subtype.ext (by simp [g2FundCoevLin_single, g2FundCoev_apply, hba])
    rw [h0, map_zero]

end FundDuality

/-! ### 3. Four Explicit Singular Vectors in $V(\omega_1) \otimes V(\omega_1)$ -/

section SingularVectors

variable {F : Type*} [Field F]

/-- Singular vector of weight `(2, 0)` in $V(\omega_1) \otimes V(\omega_1)$: `e₀ ⊗ e₀`. -/
def g2SingW1 : Fin 7 × Fin 7 → F := Pi.single (0, 0) 1

/-- Singular vector of weight `(0, 1)` in $V(\omega_1) \otimes V(\omega_1)$:
`e₀ ⊗ e₁ - v (e₁ ⊗ e₀)`. -/
def g2SingW2 (v : Fˣ) : Fin 7 × Fin 7 → F :=
  Pi.single (0, 1) 1 - (v : F) • Pi.single (1, 0) 1

/-- Singular vector of weight `(1, 0)` in $V(\omega_1) \otimes V(\omega_1)$:
`e₀ ⊗ e₃ - (1 + v²)(e₁ ⊗ e₂) + (v³ + v⁵)(e₂ ⊗ e₁) - v⁶(e₃ ⊗ e₀)`. -/
def g2SingW3 (v : Fˣ) : Fin 7 × Fin 7 → F :=
  Pi.single (0, 3) 1 - (1 + (v : F) ^ 2) • Pi.single (1, 2) 1 +
    ((v : F) ^ 3 + (v : F) ^ 5) • Pi.single (2, 1) 1 - (v : F) ^ 6 • Pi.single (3, 0) 1

private lemma g2Fund2_actE_apply {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (i : Fin 2) (u : Fin 7 × Fin 7 → F) (a b : Fin 7) :
    ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).actE i u (a, b) =
      (kronMap (g2FundActE v i) (LinearMap.id : Module.End F (Fin 7 → F)) +
        kronMap (diagEnd fun c : Fin 7 ↦
          (v : F) ^ g2WeightForm3 (g2FundWt c) (g2SimpleRoot i)) (g2FundActE v i)) u (a, b) := by
  let id7 : Module.End F (Fin 7 → F) := LinearMap.id
  let k0 : Module.End F (Fin 7 → F) := (g2FundMod v hv hv2).opK i
  have hk0 : k0 = diagEnd (fun c : Fin 7 ↦
      (v : F) ^ g2WeightForm3 (g2FundWt c) (g2SimpleRoot i)) :=
    G2WeightMod.opK_eq_diag (g2FundMod v hv hv2) i
  change (kronMap (g2FundActE v i) id7 + kronMap k0 (g2FundActE v i)) u (a, b) = _
  rw [hk0]

lemma isSingularVec_g2SingW1 {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    IsSingularVec ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) (2, 0) g2SingW1 := by
  refine ⟨fun (p : Fin 7 × Fin 7) h ↦ ?_, fun i ↦ ?_⟩
  · rcases p with ⟨a, b⟩
    change (Pi.single (0, 0) (1 : F) : Fin 7 × Fin 7 → F) (a, b) ≠ 0 at h
    have hab : (a, b) = (0, 0) := by
      by_contra hne; exact h (Pi.single_eq_of_ne hne 1)
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    change g2FundWt 0 + g2FundWt 0 = (2, 0); simp [g2FundWt_def]
  · funext ⟨(a : Fin 7), (b : Fin 7)⟩
    change _ = (0 : F)
    rw [g2Fund2_actE_apply]
    simp only [g2SingW1, LinearMap.add_apply, Pi.add_apply, kronMap_single, LinearMap.id_apply,
      diagEnd_apply, g2FundActE_single_vec]
    fin_cases i <;> simp

lemma isSingularVec_g2SingW2 {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    IsSingularVec ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) (0, 1) (g2SingW2 v) := by
  refine ⟨fun (p : Fin 7 × Fin 7) h ↦ ?_, fun i ↦ ?_⟩
  · rcases p with ⟨a, b⟩
    change g2SingW2 v (a, b) ≠ 0 at h
    fin_cases a <;> fin_cases b <;>
      simp [g2SingW2] at h <;>
      (change g2FundWt _ + g2FundWt _ = (0, 1); simp [g2FundWt_def])
  · funext ⟨(a : Fin 7), (b : Fin 7)⟩
    change _ = (0 : F)
    rw [g2Fund2_actE_apply]
    simp only [g2SingW2, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.add_apply, Pi.add_apply, kronMap_single, LinearMap.id_apply,
      diagEnd_apply, g2FundActE_single_vec]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · fin_cases a <;>
        simp only [g2FundWt_def, g2WeightForm3_eq, g2SimpleRoot_zero, Pi.single_apply,
          Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;>
        norm_num
    · simp

lemma isSingularVec_g2SingW3 {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    IsSingularVec ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) (1, 0) (g2SingW3 v) := by
  have hv0 : (v : F) ≠ 0 := v.ne_zero
  refine ⟨fun (p : Fin 7 × Fin 7) h ↦ ?_, fun i ↦ ?_⟩
  · rcases p with ⟨a, b⟩
    change g2SingW3 v (a, b) ≠ 0 at h
    fin_cases a <;> fin_cases b <;>
      simp [g2SingW3] at h <;>
      (change g2FundWt _ + g2FundWt _ = (1, 0); simp [g2FundWt_def])
  · funext ⟨(a : Fin 7), (b : Fin 7)⟩
    change _ = (0 : F)
    rw [g2Fund2_actE_apply]
    simp only [g2SingW3, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, LinearMap.add_apply, kronMap_single, LinearMap.id_apply,
      diagEnd_apply, g2FundActE_single_vec]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · fin_cases a <;> fin_cases b <;>
        simp only [g2FundWt_def, g2Q2_def, g2WeightForm3_eq, g2SimpleRoot_zero, Pi.single_apply,
          Pi.smul_apply, smul_eq_mul, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;>
        norm_num <;>
        field_simp <;> ring
    · fin_cases a <;> fin_cases b <;>
        simp only [g2FundWt_def, g2WeightForm3_eq, g2SimpleRoot_one, Pi.single_apply,
          Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod] <;>
        norm_num
      field_simp; ring

lemma isSingularVec_g2FundCoev {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    IsSingularVec ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) (0, 0) (g2FundCoev v) := by
  refine ⟨fun (p : Fin 7 × Fin 7) h ↦ ?_, fun i ↦ ?_⟩
  · rcases p with ⟨a, b⟩
    change g2FundCoev v (a, b) ≠ 0 at h
    rw [g2FundCoev_apply] at h
    have hba : b = g2FundRev a := by by_contra hne; simp [hne] at h
    subst hba; exact g2FundWt_rev_add a
  · have hE : g2FundCoevLin v (0 : Unit → F) =
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).actE i
          (g2FundCoevLin v (Pi.single () 1)) :=
      congrArg (fun f ↦ f (Pi.single () (1 : F))) ((g2FundCoevHom hv hv2).map_E i)
    rw [map_zero, g2FundCoevLin_single] at hE
    exact hE.symm

end SingularVectors

/-! ### 4. Central Double-Braid Eigenvalues `g2Char1` and `g2Char2` -/

section CentralEigenvalues

variable {F : Type*} [Field F]

/-- Central double-braid operator $C_1$ on any module `M`, obtained by tracing `g2FundMod`. -/
noncomputable def g2Char1OpHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (M : G2WeightMod F v) : G2ModHom M M :=
  leftPartialTraceDoubleBraidHom hv (g2FundMod v hv hv2) M
    (g2FundEvHom hv hv2) (g2FundCoevHom hv hv2)

/-- **Exact fundamental central eigenvalue**: on any singular vector `m` of weight `μ`,
the fundamental double-braid partial trace acts by `g2Char1 (v : F) μ`. -/
theorem leftPartialTraceDoubleBraid_g2FundMod_singular {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (M : G2WeightMod F v) {μ : ℤ × ℤ} {m : M.ι → F}
    (hm : IsSingularVec M μ m) :
    (g2Char1OpHom hv hv2 M).toFun m = g2Char1 (v : F) μ • m := by
  rw [g2Char1OpHom, leftPartialTraceDoubleBraidHom_toFun]
  have hevEq : g2EvFun (g2FundEvHom hv hv2) = g2FundEv v := LinearMap.ext fun _ ↦ rfl
  have hcoEq : g2CoevVec (g2FundCoevHom hv hv2) = g2FundCoev v := g2FundCoevLin_single v
  have hev : ∀ b c : Fin 7,
      g2FundEv v (Pi.single (b, c) 1) ≠ 0 → g2FundWt b + g2FundWt c = (0, 0) := fun b c h ↦ by
    have hcb : c = g2FundRev b := by by_contra hne; rw [g2FundEv_single] at h; simp [hne] at h
    subst hcb; exact g2FundWt_rev_add b
  have hcoev : ∀ b c : Fin 7,
      g2FundCoev v (b, c) ≠ 0 → g2FundWt b + g2FundWt c = (0, 0) := fun b c h ↦ by
    have hcb : c = g2FundRev b := by by_contra hne; rw [g2FundCoev_apply] at h; simp [hne] at h
    subst hcb; exact g2FundWt_rev_add b
  rw [hevEq, hcoEq,
    leftPartialTraceDoubleBraid_singular (g2FundMod v hv hv2) M _ _ hev hcoev hm]
  congr 1
  have hterm (b : Fin 7) :
      (∑ c : Fin 7, g2FundCoev v (b, c) * g2FundEv v (Pi.single (b, c) 1) *
        (v : F) ^ (2 * g2WeightForm3 μ (g2FundWt c))) =
      (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) (g2FundWt (g2FundRev b))) := by
    rw [Finset.sum_eq_single (g2FundRev b)]
    · simp only [g2FundCoev_apply, g2FundEv_single, ↓reduceIte]
      rw [g2FundCoevCoeff_mul_evCoeff hv2 b, ← zpow_add₀ v.ne_zero]
      congr 1; simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
    · intro c _ hne; simp [g2FundCoev_apply, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  change ∑ b : Fin 7, ∑ c : Fin 7,
      g2FundCoev v (b, c) * g2FundEv v (Pi.single (b, c) 1) *
        (v : F) ^ (2 * g2WeightForm3 μ (g2FundWt c)) = _
  simp_rw [hterm]
  have hw (w : ℤ × ℤ) (e : ℤ) (h : 2 * g2WeightForm3 (μ + (1, 1)) w = e) :
      (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) w) = (v : F) ^ e := by rw [h]
  rw [Fin.sum_univ_seven, g2Char1_def]
  simp only [g2FundRev_def, g2FundWt_def, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceSub]
  rw [hw (-1, 0) (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (1, -1) (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (-2, 1) (-(2 * (μ.1 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (0, 0) 0 (by simp [g2WeightForm3_eq]),
      hw (2, -1) (2 * (μ.1 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (-1, 1) (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (1, 0) (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring), zpow_zero]
  ring

/-- Canonical nested self-duality evaluation `(V ⊗ V) ⊗ (V ⊗ V) → 1`:
`ev₂((a, b), (c, d)) = ev(b, c) · ev(a, d)`. -/
def g2Fund2EvHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2ModHom (((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).tensor
      ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))) (G2WeightMod.trivial F v) :=
  let V := g2FundMod v hv hv2
  let ev := g2FundEvHom hv hv2
  ev.comp <| ((G2ModHom.id V).tensor (g2LeftUnitorHom V)).comp <|
    ((G2ModHom.id V).tensor (ev.tensor (G2ModHom.id V))).comp <|
      ((G2ModHom.id V).tensor (g2AssocInvHom V V V)).comp (g2AssocHom V V (V.tensor V))

/-- Canonical nested self-duality coevaluation `1 → (V ⊗ V) ⊗ (V ⊗ V)`:
`coev₂((a, b), (c, d)) = coev(a, d) · coev(b, c)`. -/
def g2Fund2CoevHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2ModHom (G2WeightMod.trivial F v)
      (((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).tensor
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))) :=
  let V := g2FundMod v hv hv2
  let coev := g2FundCoevHom hv hv2
  (g2AssocInvHom V V (V.tensor V)).comp <| ((G2ModHom.id V).tensor (g2AssocHom V V V)).comp <|
    ((G2ModHom.id V).tensor (coev.tensor (G2ModHom.id V))).comp <|
      ((G2ModHom.id V).tensor (g2LeftUnitorInvHom V)).comp coev

lemma g2Fund2EvHom_single {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (a b c d : Fin 7) :
    g2EvFun (g2Fund2EvHom hv hv2) (Pi.single ((a, b), (c, d)) 1) =
      g2FundEv v (Pi.single (b, c) 1) * g2FundEv v (Pi.single (a, d) 1) := by
  let id7 : Module.End F (Fin 7 → F) := LinearMap.id
  let lu7 : (Unit × Fin 7 → F) →ₗ[F] (Fin 7 → F) :=
    (g2LeftUnitorHom (g2FundMod v hv hv2)).toFun
  change g2FundEv v (kronMap id7 lu7 (kronMap id7 (kronMap (g2FundEvLin v) id7)
    (kronMap id7 assocLinInv (assocLin (Pi.single ((a, b), (c, d)) (1 : F)))))) = _
  rw [assocLin_single]
  have h1 : kronMap id7 assocLinInv
      (Pi.single (a, (b, (c, d))) (1 : F)) = Pi.single (a, ((b, c), d)) 1 := by
    funext ⟨x, ⟨⟨y, z⟩, w⟩⟩; rw [kronMap_single, assocLinInv_single]
    by_cases hx : x = a <;> by_cases hy : y = b <;> by_cases hz : z = c <;>
      by_cases hw : w = d <;> simp [id7, hx, hy, hz, hw]
  have h2 : kronMap id7 (kronMap (g2FundEvLin v) id7) (Pi.single (a, ((b, c), d)) (1 : F)) =
      g2FundEv v (Pi.single (b, c) 1) • Pi.single (a, ((), d)) 1 := by
    funext ⟨x, ⟨u, w⟩⟩; cases u; rw [kronMap_single, kronMap_single]
    by_cases hx : x = a <;> by_cases hw : w = d <;> simp [id7, g2FundEvLin, hx, hw]
  have h3 : kronMap id7 lu7 (Pi.single (a, ((), d)) (1 : F)) = Pi.single (a, d) 1 := by
    funext ⟨x, w⟩; rw [kronMap_single]
    change (Pi.single a (1 : F) : Fin 7 → F) x *
        (Pi.single ((), d) (1 : F) : Unit × Fin 7 → F) ((), w) =
      (Pi.single (a, d) (1 : F) : Fin 7 × Fin 7 → F) (x, w)
    by_cases hx : x = a <;> by_cases hw : w = d <;> simp [hx, hw]
  rw [h1, h2, map_smul, map_smul, h3, smul_eq_mul]

lemma g2Fund2CoevHom_single {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (a b c d : Fin 7) :
    g2CoevVec (g2Fund2CoevHom hv hv2) ((a, b), (c, d)) =
      g2FundCoev v (a, d) * g2FundCoev v (b, c) := by
  let id7 : Module.End F (Fin 7 → F) := LinearMap.id
  let lui7 : (Fin 7 → F) →ₗ[F] (Unit × Fin 7 → F) :=
    (g2LeftUnitorInvHom (g2FundMod v hv hv2)).toFun
  change (assocLinInv (kronMap id7 assocLin (kronMap id7 (kronMap (g2FundCoevLin v) id7)
    (kronMap id7 lui7 (g2FundCoevLin v (Pi.single () 1)))))) ((a, b), (c, d)) = _
  rw [g2FundCoevLin_single, assocLinInv_apply]
  conv_lhs => rw [g2FundCoev_eq_sum v]
  simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hstep (x y : Fin 7) : kronMap id7 lui7 (Pi.single (x, y) (1 : F)) =
      Pi.single (x, ((), y)) 1 := by
    funext ⟨u, ⟨w₀, w⟩⟩; cases w₀; rw [kronMap_single]
    change (Pi.single x (1 : F) : Fin 7 → F) u * (Pi.single y (1 : F) : Fin 7 → F) w =
      (Pi.single (x, ((), y)) (1 : F) : Fin 7 × (Unit × Fin 7) → F) (u, ((), w))
    by_cases hx : u = x <;> by_cases hy : w = y <;> simp [hx, hy]
  rw [Finset.sum_eq_single a]
  · rw [hstep, ← LinearMap.comp_apply, kronMap_comp, LinearMap.id_comp, kronMap_single]
    simp only [id7, LinearMap.id_apply, Pi.single_eq_same, one_mul, LinearMap.comp_apply,
      assocLin_apply, kronMap_single, g2FundCoevLin_single, g2FundCoev_apply]
    by_cases hd : d = g2FundRev a <;> simp [hd]
  · intro x _ hxa
    rw [hstep, ← LinearMap.comp_apply, kronMap_comp, LinearMap.id_comp, kronMap_single]
    simp [id7, Pi.single_eq_of_ne (Ne.symm hxa)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Adjoint-projected coevaluation `1 → (V ⊗ V) ⊗ (V ⊗ V)` obtained by composing
`g2Fund2CoevHom` with `id ⊗ g2AdjProjHom`. -/
noncomputable def g2AdjCoevHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) :
    G2ModHom (G2WeightMod.trivial F v)
      (((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)).tensor
        ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))) :=
  ((G2ModHom.id ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2))).tensor
    (g2AdjProjHom hv hv2)).comp (g2Fund2CoevHom hv hv2)

/-- Central double-braid operator $C_2$ on any module `M`, obtained by tracing `g2AdjProj`
inside $V \otimes V$. -/
noncomputable def g2Char2OpHom {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (M : G2WeightMod F v) : G2ModHom M M :=
  leftPartialTraceDoubleBraidHom hv
    ((g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)) M
    (g2Fund2EvHom hv hv2) (g2AdjCoevHom hv hv2)

/-- **Exact adjoint central eigenvalue**: on any singular vector `m` of weight `μ`,
the adjoint-projected double-braid partial trace acts by `g2Char2 (v : F) μ`. -/
theorem leftPartialTraceDoubleBraid_g2Adj_singular {v : Fˣ} (hv : ValidParam v)
    (hv2 : (v : F) ^ 2 + 1 ≠ 0) (hv12 : (v : F) ^ 12 + 1 ≠ 0)
    (M : G2WeightMod F v) {μ : ℤ × ℤ} {m : M.ι → F} (hm : IsSingularVec M μ m) :
    (g2Char2OpHom hv hv2 M).toFun m = g2Char2 (v : F) μ • m := by
  rw [g2Char2OpHom, leftPartialTraceDoubleBraidHom_toFun]
  let V2 := (g2FundMod v hv hv2).tensor (g2FundMod v hv hv2)
  let ev2 : ((Fin 7 × Fin 7) × (Fin 7 × Fin 7) → F) →ₗ[F] F :=
    g2EvFun (g2Fund2EvHom hv hv2)
  let co2 : (Fin 7 × Fin 7) × (Fin 7 × Fin 7) → F := g2CoevVec (g2Fund2CoevHom hv hv2)
  let coAdj : (Fin 7 × Fin 7) × (Fin 7 × Fin 7) → F := g2CoevVec (g2AdjCoevHom hv hv2)
  have hco2 (a b c d : Fin 7) : co2 ((a, b), (c, d)) =
      g2FundCoev v (a, d) * g2FundCoev v (b, c) := g2Fund2CoevHom_single hv hv2 a b c d
  have hev2 (a b c d : Fin 7) : ev2 (Pi.single ((a, b), (c, d)) 1) =
      g2FundEv v (Pi.single (b, c) 1) * g2FundEv v (Pi.single (a, d) 1) :=
    g2Fund2EvHom_single hv hv2 a b c d
  have hev : ∀ p q : V2.ι, g2EvFun (g2Fund2EvHom hv hv2) (Pi.single (p, q) 1) ≠ 0 →
      V2.wt p + V2.wt q = (0, 0) := fun p q h ↦ ((g2Fund2EvHom hv hv2).map_wt (p, q) () h).symm
  have hcoev : ∀ p q : V2.ι, g2CoevVec (g2AdjCoevHom hv hv2) (p, q) ≠ 0 →
      V2.wt p + V2.wt q = (0, 0) := fun p q h ↦ (g2AdjCoevHom hv hv2).map_wt () (p, q) h
  rw [leftPartialTraceDoubleBraid_singular V2 M _ _ hev hcoev hm]
  congr 1
  have hcoev_val (a b c d : Fin 7) : coAdj ((a, b), (c, d)) =
      g2FundCoevCoeff v a * g2FundCoevCoeff v b *
        g2AdjProj hv hv2 (Pi.single (g2FundRev b, g2FundRev a) 1) (c, d) := by
    let id49 : Module.End F (Fin 7 × Fin 7 → F) := LinearMap.id
    change kronMap id49 (g2AdjProj hv hv2) co2 ((a, b), (c, d)) = _
    have hexp : co2 =
        ∑ p : Fin 7 × Fin 7, ∑ q : Fin 7 × Fin 7, co2 (p, q) • Pi.single (p, q) 1 := by
      funext ⟨p, q⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
      · simp
      · intro q' _ hq; simp [Ne.symm hq]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro p' _ hp; refine Finset.sum_eq_zero fun q' _ ↦ by simp [Ne.symm hp]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hexp, map_sum, Finset.sum_apply]
    simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
      id49, LinearMap.id_apply, Pi.single_apply]
    rw [Finset.sum_eq_single (a, b)]
    · simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (g2FundRev b)]
      · rw [Finset.sum_eq_single (g2FundRev a)]
        · simp only [hco2, g2FundCoev_apply, ↓reduceIte]
        · intro y _ hya; simp [hco2, g2FundCoev_apply, hya]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hxb; refine Finset.sum_eq_zero fun y _ ↦ by simp [hco2, g2FundCoev_apply, hxb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hp]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsum :
      (∑ p : Fin 7 × Fin 7, ∑ q : Fin 7 × Fin 7,
        coAdj (p, q) * ev2 (Pi.single (p, q) 1) *
          (v : F) ^ (2 * g2WeightForm3 μ (g2FundProdWt q))) =
      ∑ q : Fin 7 × Fin 7, g2AdjProj hv hv2 (Pi.single q 1) q *
        (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) (g2FundProdWt q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨c, d⟩ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (g2FundRev d)]
    · rw [Finset.sum_eq_single (g2FundRev c)]
      · simp only [hcoev_val, hev2, g2FundRev_invol, g2FundEv_single, ↓reduceIte]
        have hm1 : g2FundCoevCoeff v (g2FundRev d) * g2FundEvCoeff v (g2FundRev d) =
            (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2FundWt d)) := by
          simpa [g2FundRev_invol] using g2FundCoevCoeff_mul_evCoeff hv2 (g2FundRev d)
        have hm2 : g2FundCoevCoeff v (g2FundRev c) * g2FundEvCoeff v (g2FundRev c) =
            (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2FundWt c)) := by
          simpa [g2FundRev_invol] using g2FundCoevCoeff_mul_evCoeff hv2 (g2FundRev c)
        calc g2FundCoevCoeff v (g2FundRev d) * g2FundCoevCoeff v (g2FundRev c) *
              g2AdjProj hv hv2 (Pi.single (c, d) 1) (c, d) *
              (g2FundEvCoeff v (g2FundRev c) * g2FundEvCoeff v (g2FundRev d)) *
              (v : F) ^ (2 * g2WeightForm3 μ (g2FundProdWt (c, d)))
            = g2AdjProj hv hv2 (Pi.single (c, d) 1) (c, d) *
              ((g2FundCoevCoeff v (g2FundRev c) * g2FundEvCoeff v (g2FundRev c)) *
                (g2FundCoevCoeff v (g2FundRev d) * g2FundEvCoeff v (g2FundRev d)) *
                (v : F) ^ (2 * g2WeightForm3 μ (g2FundProdWt (c, d)))) := by ring
          _ = g2AdjProj hv hv2 (Pi.single (c, d) 1) (c, d) *
              ((v : F) ^ (2 * g2WeightForm3 (1, 1) (g2FundWt c)) *
                (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2FundWt d)) *
                (v : F) ^ (2 * g2WeightForm3 μ (g2FundProdWt (c, d)))) := by rw [hm1, hm2]
          _ = _ := by
              rw [← zpow_add₀ v.ne_zero, ← zpow_add₀ v.ne_zero]; congr 2
              simp only [g2FundProdWt_def, g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
      · intro b _ hbc
        have hne : c ≠ g2FundRev b := fun heq ↦ hbc (by rw [heq, g2FundRev_invol])
        simp [hev2, g2FundEv_single, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ had
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : d ≠ g2FundRev a := fun heq ↦ had (by rw [heq, g2FundRev_invol])
      simp [hev2, g2FundEv_single, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  change (∑ p : Fin 7 × Fin 7, ∑ q : Fin 7 × Fin 7,
      coAdj (p, q) * ev2 (Pi.single (p, q) 1) *
        (v : F) ^ (2 * g2WeightForm3 μ (g2FundProdWt q))) = g2Char2 (v : F) μ
  rw [hsum]
  obtain ⟨M2, M4A, M4B, M7, hBM, ht2, ht4A, ht4B, ht7⟩ :=
    g2AdjProj_hasBlockMats_traces hv hv2 hv12
  rw [hBM.sum_diag_weight (fun w ↦ (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) w)),
    ht2, ht4A, ht4B, ht7]
  have hw (w : ℤ × ℤ) (e : ℤ) (h : 2 * g2WeightForm3 (μ + (1, 1)) w = e) :
      (v : F) ^ (2 * g2WeightForm3 (μ + (1, 1)) w) = (v : F) ^ e := by rw [h]
  rw [g2Char2_def]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, Fin.sum_univ_six,
    Fin.sum_univ_four, Fin.sum_univ_two, g2B2Idx_def, g2B4AIdx_def, g2B4BIdx_def,
    g2FundProdWt_def, g2FundWt_def, Prod.mk_add_mk, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  norm_num only
  rw [hw (0, 1) (6 * (μ.1 + 1) + 12 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (3, -1) (6 * (μ.1 + 1) + 6 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (-3, 2) (6 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (3, -2) (-(6 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (-3, 1) (-(6 * (μ.1 + 1) + 6 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (0, -1) (-(6 * (μ.1 + 1) + 12 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (-2, 1) (-(2 * (μ.1 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (-1, 1) (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (1, -1) (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (2, -1) (2 * (μ.1 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (-1, 0) (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))) (by simp [g2WeightForm3_eq]; ring),
      hw (1, 0) (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) (by simp [g2WeightForm3_eq]; ring),
      hw (0, 0) 0 (by simp [g2WeightForm3_eq]), zpow_zero]
  ring

end CentralEigenvalues

end G2Quantum

end CategoryTheory
