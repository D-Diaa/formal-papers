module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum

/-!
# Entanglement-Assisted Quantum Error-Correcting Codes and Knill–Laflamme Criteria

This module develops the Hilbert-space foundations of `q`-ary Entanglement-Assisted Quantum
Error-Correcting Codes (EAQECCs) on joint Alice–Bob register spaces
`EAQuditSpace Q ι c = EuclideanSpace ℂ ((ι ⊕ Fin c) → Q)`, where Alice holds `n = |ι|` noisy
channel qudits and Bob holds `c` noiseless pre-shared entangled qudits (ebits):

1. Computational basis kets `eaKet` and the operator–matrix correspondence `eaMatOp` / `eaOpMat`.
2. Register-local and channel-only operator support predicates `IsRegisterSupportedOn` and
   `IsChannelSupportedOn`, closed under support enlargement, adjoints, and operator composition.
3. Knill–Laflamme channel error detection (`DetectsChannelErrors`), orthogonal-state channel error
   detection (`DetectsChannelErrorsOrthogonal`) and their equivalence, active channel error
   correction (`CorrectsChannelErrors`) and its equivalence with `(2 * e)`-detection, and
   `[[n, k, d; c]]_q` EAQECC / MDS EAQECC predicates (`IsEAQECC`, `IsMDSEAQECC`).

## Main declarations

* `EntanglementAssisted.EAQuditSpace`: joint `(n + c)`-qudit complex Hilbert space.
* `EntanglementAssisted.eaMatOp` and `EntanglementAssisted.eaOpMat`: matrix–operator equivalence.
* `EntanglementAssisted.IsRegisterSupportedOn` and `EntanglementAssisted.IsChannelSupportedOn`:
  register-subset and Alice-channel operator support predicates.
* `EntanglementAssisted.DetectsChannelErrors` and `EntanglementAssisted.CorrectsChannelErrors`:
  Knill–Laflamme channel error detection and active error correction predicates.
* `EntanglementAssisted.detectsChannelErrors_two_mul_iff_correctsChannelErrors`: equivalence of
  `(2 * e)`-error detection and `e`-error correction on Alice's channel register.
* `EntanglementAssisted.IsEAQECC` and `EntanglementAssisted.IsMDSEAQECC`: `[[n, k, d; c]]_q`
  EAQECC and Quantum Singleton-optimal MDS EAQECC predicates.
-/

public section

noncomputable section

namespace EntanglementAssisted

open scoped ComplexOrder Matrix

/-! ### 1. Joint Alice–Bob Hilbert Space and Operator–Matrix Correspondence -/

section HilbertSpace

/-- The joint `(n + c)`-qudit complex Hilbert space `EuclideanSpace ℂ ((ι ⊕ Fin c) → Q)` of an
entanglement-assisted quantum system with channel coordinate type `ι`, `c` noiseless ebits `Fin c`,
and qudit alphabet `Q`. -/
abbrev EAQuditSpace (Q ι : Type*) (c : ℕ) := EuclideanSpace ℂ ((ι ⊕ Fin c) → Q)

/-- Computational basis ket `|x⟩ ∈ EAQuditSpace Q ι c` associated with a joint configuration
`x : (ι ⊕ Fin c) → Q`. -/
def eaKet {Q ι : Type*} [Fintype ι] [DecidableEq Q] {c : ℕ}
    (x : (ι ⊕ Fin c) → Q) : EAQuditSpace Q ι c := EuclideanSpace.single x 1

/-- Defining formula for `eaKet`. -/
theorem eaKet_def {Q ι : Type*} [Fintype ι] [DecidableEq Q] {c : ℕ}
    (x : (ι ⊕ Fin c) → Q) :
    eaKet x = EuclideanSpace.single x 1 :=by rfl

/-- Coordinate amplitude `(eaKet x).ofLp y` equals `if y = x then 1 else 0`. -/
theorem eaKet_ofLp_apply {Q ι : Type*} [Fintype ι] [DecidableEq Q] {c : ℕ}
    (x y : (ι ⊕ Fin c) → Q) :
    (eaKet x).ofLp y = if y = x then 1 else 0 := by
  rw [eaKet_def, PiLp.ofLp_single, Pi.single_apply]

/-- Linear operator on `EAQuditSpace Q ι c` induced by a complex matrix in the computational
basis. -/
def eaMatOp {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ) :
    EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c :=
  (WithLp.linearEquiv 2 ℂ (((ι ⊕ Fin c) → Q) → ℂ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℂ (((ι ⊕ Fin c) → Q) → ℂ)).toLinearMap)

/-- Defining coordinate action of `eaMatOp M`. -/
theorem eaMatOp_ofLp_apply {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ)
    (v : EAQuditSpace Q ι c) (x : (ι ⊕ Fin c) → Q) :
    (eaMatOp M v).ofLp x = ∑ y : (ι ⊕ Fin c) → Q, M x y * v.ofLp y :=by rfl

/-- Computational-basis matrix of a linear operator `E` on `EAQuditSpace Q ι c`. -/
def eaOpMat {Q ι : Type*} {c : ℕ}
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) :
    Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ := let _ := Classical.decEq ((ι ⊕ Fin c) → Q)
  fun x y ↦ (E (EuclideanSpace.single y 1)).ofLp x

/-- Defining entry formula for `eaOpMat E`. -/
theorem eaOpMat_apply {Q ι : Type*} {c : ℕ}
    [DecidableEq (((ι ⊕ Fin c) → Q))]
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c)
    (x y : (ι ⊕ Fin c) → Q) :
    eaOpMat E x y = (E (EuclideanSpace.single y 1)).ofLp x := by
  dsimp [eaOpMat]
  refine congrArg (fun v : EAQuditSpace Q ι c ↦ (E v).ofLp x) ?_
  apply PiLp.ext
  intro z
  simp

/-- `eaOpMat` is a left inverse of `eaMatOp`. -/
@[simp]
theorem eaOpMat_eaMatOp {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ) :
    eaOpMat (eaMatOp M) = M := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  ext x y
  rw [eaOpMat_apply, eaMatOp_ofLp_apply]
  simp

/-- Every vector `v : EAQuditSpace Q ι c` expands in computational basis kets. -/
theorem eq_sum_ofLp_smul_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (v : EuclideanSpace ℂ Ω) :
    v = ∑ y : Ω, v.ofLp y • EuclideanSpace.single y (1 : ℂ) := by
  ext x
  simp [Pi.single_apply]

/-- `eaMatOp` is a left inverse of `eaOpMat`. -/
@[simp]
theorem eaMatOp_eaOpMat {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) :
    eaMatOp (eaOpMat E) = E := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  ext v x
  have hv := eq_sum_ofLp_smul_single v
  conv_rhs => rw [hv, map_sum]
  rw [eaMatOp_ofLp_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, eaOpMat_apply]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- `eaOpMat` intertwines operator composition with matrix multiplication. -/
@[simp]
theorem eaOpMat_comp {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (E₁ E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) :
    eaOpMat (E₁.comp E₂) = eaOpMat E₁ * eaOpMat E₂ := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  ext x y
  rw [eaOpMat_apply, LinearMap.comp_apply, ← eaMatOp_eaOpMat E₁, eaOpMat_eaMatOp,
    eaMatOp_ofLp_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [eaOpMat_apply E₂ z y]

/-- `eaMatOp` intertwines matrix multiplication with operator composition. -/
@[simp]
theorem eaMatOp_mul {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M₁ M₂ : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ) :
    eaMatOp (M₁ * M₂) = (eaMatOp M₁).comp (eaMatOp M₂) := by
  apply Function.LeftInverse.injective eaMatOp_eaOpMat
  rw [eaOpMat_comp, eaOpMat_eaMatOp, eaOpMat_eaMatOp, eaOpMat_eaMatOp]

/-- Inner product formula `⟪u, eaMatOp M v⟫ = ∑ x, ∑ y, star (u x) * M x y * v y`. -/
theorem inner_eaMatOp {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ)
    (u v : EAQuditSpace Q ι c) :
    inner ℂ u (eaMatOp M v) =
      ∑ x : (ι ⊕ Fin c) → Q, ∑ y : (ι ⊕ Fin c) → Q,
        star (u.ofLp x) * M x y * v.ofLp y := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [RCLike.inner_apply, eaMatOp_ofLp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (M x y * v.ofLp y) * star (u.ofLp x) = star (u.ofLp x) * M x y * v.ofLp y
  ring

/-- Adjoint identity `⟪eaMatOp M u, v⟫ = ⟪u, eaMatOp Mᴴ v⟫` for `eaMatOp`. -/
theorem inner_eaMatOp_left {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix (((ι ⊕ Fin c) → Q)) (((ι ⊕ Fin c) → Q)) ℂ)
    (u v : EAQuditSpace Q ι c) :
    inner ℂ (eaMatOp M u) v = inner ℂ u (eaMatOp Mᴴ v) := by
  rw [← inner_conj_symm (eaMatOp M u) v, inner_eaMatOp, inner_eaMatOp]
  simp only [RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

end HilbertSpace

/-! ### 2. Register-Local and Channel-Only Quantum Error Operators -/

section ChannelSupport

variable {Q ι : Type*} {c : ℕ}

/-- A linear operator `E` on `EAQuditSpace Q ι c` is supported on a subset `T : Finset (ι ⊕ Fin c)`
of registers if it acts via some local matrix on `T → Q` and as the Kronecker delta outside `T`. -/
def IsRegisterSupportedOn (T : Finset (ι ⊕ Fin c))
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) : Prop := ∃ Mloc : Matrix (T → Q) (T → Q) ℂ,
    ∀ x y : (ι ⊕ Fin c) → Q,
      eaOpMat E x y =
        @ite ℂ (∀ j, j ∉ T → x j = y j) (Classical.propDecidable _)
          (Mloc (fun j : T ↦ x j.1) (fun j : T ↦ y j.1)) 0

/-- Defining formula for `IsRegisterSupportedOn`. -/
theorem isRegisterSupportedOn_def (T : Finset (ι ⊕ Fin c))
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) :
    IsRegisterSupportedOn T E ↔
      ∃ Mloc : Matrix (T → Q) (T → Q) ℂ,
        ∀ x y : (ι ⊕ Fin c) → Q,
          eaOpMat E x y =
            @ite ℂ (∀ j, j ∉ T → x j = y j) (Classical.propDecidable _)
              (Mloc (fun j : T ↦ x j.1) (fun j : T ↦ y j.1)) 0 :=by rfl

/-- A linear operator `E` on `EAQuditSpace Q ι c` is **channel-supported** on `S : Finset ι` if its
support lies inside Alice's channel registers `Sum.inl '' S` (acting trivially as the identity on
`ι \ S` and on all `c` of Bob's noiseless ebits `Fin c`). -/
def IsChannelSupportedOn (S : Finset ι)
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) : Prop :=
  IsRegisterSupportedOn (S.map ⟨Sum.inl, Sum.inl_injective⟩) E

/-- Defining equation for `IsChannelSupportedOn`. -/
theorem isChannelSupportedOn_def (S : Finset ι)
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c) :
    IsChannelSupportedOn S E ↔
      IsRegisterSupportedOn (S.map ⟨Sum.inl, Sum.inl_injective⟩) E :=by rfl

/-- Monotonicity of `IsRegisterSupportedOn` under register-subset inclusion `T₁ ⊆ T₂`. -/
theorem IsRegisterSupportedOn.mono {T₁ T₂ : Finset (ι ⊕ Fin c)}
    {E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c}
    (hE : IsRegisterSupportedOn T₁ E) (hsub : T₁ ⊆ T₂) :
    IsRegisterSupportedOn T₂ E := by
  classical
  rw [isRegisterSupportedOn_def] at hE ⊢
  obtain ⟨M₁, hM₁⟩ := hE
  refine ⟨fun x₂ y₂ ↦
    if ∀ j : T₂, j.1 ∉ T₁ → x₂ j = y₂ j then
      M₁ (fun j : T₁ ↦ x₂ ⟨j.1, hsub j.2⟩) (fun j : T₁ ↦ y₂ ⟨j.1, hsub j.2⟩)
    else 0, fun x y ↦ ?_⟩
  rw [hM₁ x y]
  by_cases h₂ : ∀ j, j ∉ T₂ → x j = y j
  · rw [ite_eq_left h₂]
    by_cases h₁ : ∀ j, j ∉ T₁ → x j = y j
    · have h₁' : ∀ j : T₂, j.1 ∉ T₁ → x j.1 = y j.1 := fun j hj ↦ h₁ j.1 hj
      dsimp only
      rw [ite_eq_left h₁, ite_eq_left h₁']
    · have h₁' : ¬ ∀ j : T₂, j.1 ∉ T₁ → x j.1 = y j.1 := by
        intro hc
        apply h₁
        intro j hj₁
        by_cases hj₂ : j ∈ T₂
        · exact hc ⟨j, hj₂⟩ hj₁
        · exact h₂ j hj₂
      dsimp only
      rw [ite_eq_right h₁, ite_eq_right h₁']
  · have h₁ : ¬ ∀ j, j ∉ T₁ → x j = y j :=
      fun hc ↦ h₂ fun j hj₂ ↦ hc j fun hj₁ ↦ hj₂ (hsub hj₁)
    rw [ite_eq_right h₁, ite_eq_right h₂]

/-- Monotonicity of `IsChannelSupportedOn` under channel-subset inclusion `S₁ ⊆ S₂`. -/
theorem IsChannelSupportedOn.mono {S₁ S₂ : Finset ι}
    {E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c}
    (hE : IsChannelSupportedOn S₁ E) (hsub : S₁ ⊆ S₂) :
    IsChannelSupportedOn S₂ E := by
  rw [isChannelSupportedOn_def] at hE ⊢
  exact hE.mono (Finset.map_subset_map.mpr hsub)

/-- `IsRegisterSupportedOn T` is preserved under taking the Hilbert-space adjoint
`eaMatOp (eaOpMat E)ᴴ`. -/
theorem IsRegisterSupportedOn.conjTranspose [Fintype Q] [Fintype ι] [DecidableEq ι]
    {T : Finset (ι ⊕ Fin c)}
    {E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c}
    (hE : IsRegisterSupportedOn T E) :
    IsRegisterSupportedOn T (eaMatOp (eaOpMat E)ᴴ) := by
  rw [isRegisterSupportedOn_def] at hE ⊢
  obtain ⟨Mloc, hM⟩ := hE
  refine ⟨Mlocᴴ, fun x y ↦ ?_⟩
  rw [eaOpMat_eaMatOp, Matrix.conjTranspose_apply, hM y x]
  by_cases h : ∀ j, j ∉ T → x j = y j
  · have h' : ∀ j, j ∉ T → y j = x j := fun j hj ↦ (h j hj).symm
    rw [ite_eq_left h', ite_eq_left h, Matrix.conjTranspose_apply]
  · have h' : ¬ ∀ j, j ∉ T → y j = x j := fun hc ↦ h fun j hj ↦ (hc j hj).symm
    rw [ite_eq_right h', ite_eq_right h, star_zero]

/-- `IsChannelSupportedOn S` is preserved under taking the Hilbert-space adjoint. -/
theorem IsChannelSupportedOn.conjTranspose [Fintype Q] [Fintype ι] [DecidableEq ι]
    {S : Finset ι}
    {E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c}
    (hE : IsChannelSupportedOn S E) :
    IsChannelSupportedOn S (eaMatOp (eaOpMat E)ᴴ) := IsRegisterSupportedOn.conjTranspose hE

/-- Two operators supported on the same register subset `T` have composition supported on `T`. -/
theorem IsRegisterSupportedOn.comp_same [Finite Q] [Finite ι]
    {T : Finset (ι ⊕ Fin c)}
    {E₁ E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c}
    (h₁ : IsRegisterSupportedOn T E₁) (h₂ : IsRegisterSupportedOn T E₂) :
    IsRegisterSupportedOn T (E₁.comp E₂) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite ι
  rw [isRegisterSupportedOn_def] at h₁ h₂ ⊢
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  refine ⟨M₁ * M₂, fun x y ↦ ?_⟩
  rw [eaOpMat_comp, Matrix.mul_apply]
  by_cases hxy : ∀ j, j ∉ T → x j = y j
  · rw [ite_eq_left hxy, Matrix.mul_apply]
    let liftCfg : (T → Q) → ((ι ⊕ Fin c) → Q) :=
      fun w j ↦ if hj : j ∈ T then w ⟨j, hj⟩ else y j
    have hlift_inj : Function.Injective liftCfg := by
      intro w₁ w₂ heq
      ext ⟨j, hj⟩
      have h1 := congrFun heq j
      simpa [liftCfg, hj] using h1
    let embCfg : (T → Q) ↪ ((ι ⊕ Fin c) → Q) := ⟨liftCfg, hlift_inj⟩
    have hsub_zero : ∀ z ∈ (Finset.univ : Finset ((ι ⊕ Fin c) → Q)),
        z ∉ (Finset.univ : Finset (T → Q)).map embCfg →
        eaOpMat E₁ x z * eaOpMat E₂ z y = 0 := by
      intro z _ hz_not
      have hz : ¬ ∀ j, j ∉ T → z j = y j := by
        intro hzy
        apply hz_not
        rw [Finset.mem_map]
        refine ⟨fun j : T ↦ z j.1, Finset.mem_univ _, ?_⟩
        ext j
        by_cases hj : j ∈ T <;> simp [embCfg, liftCfg, hj, hzy j]
      rw [hM₂ z y, ite_eq_right hz, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub_zero, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [embCfg, Function.Embedding.coeFn_mk]
    have hxz : ∀ j, j ∉ T → x j = liftCfg w j := fun j hj ↦ by simp [liftCfg, hj, hxy j hj]
    have hzy : ∀ j, j ∉ T → liftCfg w j = y j := fun j hj ↦ by simp [liftCfg, hj]
    have hw : (fun j : T ↦ liftCfg w j.1) = w := by ext ⟨j, hj⟩; simp [liftCfg, hj]
    rw [hM₁ x (liftCfg w), hM₂ (liftCfg w) y, ite_eq_left hxz, ite_eq_left hzy, hw]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hzy : ∀ j, j ∉ T → z j = y j
    · have hxz : ¬ ∀ j, j ∉ T → x j = z j :=
        fun hc ↦ hxy fun j hj ↦ (hc j hj).trans (hzy j hj)
      rw [hM₁ x z, ite_eq_right hxz, zero_mul]
    · rw [hM₂ z y, ite_eq_right hzy, mul_zero]

/-- Composition of channel-supported operators `E₁` on `S₁` and `E₂` on `S₂` is channel-supported
on `S₁ ∪ S₂`. -/
theorem IsChannelSupportedOn.comp [Finite Q] [Finite ι] [DecidableEq ι] {S₁ S₂ : Finset ι}
    {E₁ E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c}
    (h₁ : IsChannelSupportedOn S₁ E₁) (h₂ : IsChannelSupportedOn S₂ E₂) :
    IsChannelSupportedOn (S₁ ∪ S₂) (E₁.comp E₂) :=
  (h₁.mono Finset.subset_union_left).comp_same (h₂.mono Finset.subset_union_right)

end ChannelSupport

/-! ### 3. Knill–Laflamme Error Detection, Error Correction, and EAQECC Parameters -/

section EAQECCDefs

variable {Q ι : Type*} [Fintype Q] [Fintype ι] [DecidableEq ι] {c : ℕ}

/-- **Knill–Laflamme channel error detection**: a subspace `C ≤ EAQuditSpace Q ι c` detects all
channel errors of weight at most `t` if every operator `E` supported on `≤ t` channel qudits acts
as a scalar multiple of the identity when compressed to `C`. -/
def DetectsChannelErrors (t : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) : Prop :=
  ∀ (S : Finset ι), S.card ≤ t →
    ∀ E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c, IsChannelSupportedOn S E →
      ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C, inner ℂ u (E v) = μ * inner ℂ u v

/-- Defining formula for `DetectsChannelErrors`. -/
theorem detectsChannelErrors_def (t : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    DetectsChannelErrors t C ↔
      ∀ (S : Finset ι), S.card ≤ t →
        ∀ E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c, IsChannelSupportedOn S E →
          ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C, inner ℂ u (E v) = μ * inner ℂ u v :=by rfl

/-- **Orthogonal-state channel error detection**: every channel error operator `E` supported on at
most `t` channel qudits maps each vector `v ∈ C` orthogonally to every `u ∈ C` satisfying
`⟪u, v⟫ = 0`. -/
def DetectsChannelErrorsOrthogonal (t : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) : Prop :=
  ∀ (S : Finset ι), S.card ≤ t →
    ∀ E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c, IsChannelSupportedOn S E →
      ∀ u ∈ C, ∀ v ∈ C, inner ℂ u v = 0 → inner ℂ u (E v) = 0

/-- Defining formula for `DetectsChannelErrorsOrthogonal`. -/
theorem detectsChannelErrorsOrthogonal_def (t : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    DetectsChannelErrorsOrthogonal t C ↔
      ∀ (S : Finset ι), S.card ≤ t →
        ∀ E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c, IsChannelSupportedOn S E →
          ∀ u ∈ C, ∀ v ∈ C, inner ℂ u v = 0 → inner ℂ u (E v) = 0 :=by rfl

/-- Monotonicity of `DetectsChannelErrors` in the weight bound `t₁ ≤ t₂`. -/
theorem DetectsChannelErrors.mono {t₁ t₂ : ℕ} {C : Submodule ℂ (EAQuditSpace Q ι c)}
    (h : DetectsChannelErrors t₂ C) (ht : t₁ ≤ t₂) :
    DetectsChannelErrors t₁ C :=
  fun S hS E hE ↦ h S (hS.trans ht) E hE

/-- Helper: on any complex inner-product space `C`, if a linear operator `E` sends orthogonal pairs
in `C` to orthogonal pairs (`⟪u, v⟫ = 0 → ⟪u, E v⟫ = 0`), then `E` acts as `μ • id` on `C`. -/
theorem exists_scalar_of_orthogonal_preserving (C : Submodule ℂ (EAQuditSpace Q ι c))
    (E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c)
    (horth : ∀ u ∈ C, ∀ v ∈ C, inner ℂ u v = 0 → inner ℂ u (E v) = 0) :
    ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C, inner ℂ u (E v) = μ * inner ℂ u v := by
  let K := Module.finrank ℂ C
  let b : OrthonormalBasis (Fin K) ℂ C := stdOrthonormalBasis ℂ C
  by_cases hK : K = 0
  · refine ⟨0, fun u hu v _ ↦ ?_⟩
    have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hK
    rw [hbot, Submodule.mem_bot] at hu
    subst hu
    simp
  · have i₀ : Fin K := ⟨0, Nat.pos_of_ne_zero hK⟩
    let μ : ℂ := inner ℂ (b i₀ : EAQuditSpace Q ι c) (E (b i₀ : EAQuditSpace Q ι c))
    have hdiag (i : Fin K) :
        inner ℂ (b i : EAQuditSpace Q ι c) (E (b i : EAQuditSpace Q ι c)) = μ := by
      by_cases hij : i = i₀
      · subst hij; rfl
      · have hnorm_i : inner ℂ (b i : EAQuditSpace Q ι c) (b i : EAQuditSpace Q ι c) = 1 := by
          simpa only [Submodule.coe_inner] using b.inner_eq_one i
        have hnorm_0 : inner ℂ (b i₀ : EAQuditSpace Q ι c) (b i₀ : EAQuditSpace Q ι c) = 1 := by
          simpa only [Submodule.coe_inner] using b.inner_eq_one i₀
        have hij_orth : inner ℂ (b i : EAQuditSpace Q ι c) (b i₀ : EAQuditSpace Q ι c) = 0 := by
          simpa only [Submodule.coe_inner] using b.orthonormal.2 hij
        have hji_orth : inner ℂ (b i₀ : EAQuditSpace Q ι c) (b i : EAQuditSpace Q ι c) = 0 := by
          simpa only [Submodule.coe_inner] using b.orthonormal.2 (Ne.symm hij)
        have h_ij0 : inner ℂ (b i : EAQuditSpace Q ι c) (E (b i₀ : EAQuditSpace Q ι c)) = 0 :=
          horth _ (b i).2 _ (b i₀).2 hij_orth
        have h_ji0 : inner ℂ (b i₀ : EAQuditSpace Q ι c) (E (b i : EAQuditSpace Q ι c)) = 0 :=
          horth _ (b i₀).2 _ (b i).2 hji_orth
        have h_pm_orth : inner ℂ ((b i : EAQuditSpace Q ι c) + (b i₀ : EAQuditSpace Q ι c))
            ((b i : EAQuditSpace Q ι c) - (b i₀ : EAQuditSpace Q ι c)) = 0 := by
          rw [inner_add_left, inner_sub_right, inner_sub_right, hnorm_i, hnorm_0, hij_orth,
            hji_orth]
          ring
        have h_pm := horth _ (C.add_mem (b i).2 (b i₀).2) _ (C.sub_mem (b i).2 (b i₀).2) h_pm_orth
        rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right, h_ij0, h_ji0]
          at h_pm
        exact sub_eq_zero.mp (by linear_combination h_pm)
    refine ⟨μ, fun u hu v hv ↦ ?_⟩
    have hu_exp : u = ∑ i : Fin K, (b.repr ⟨u, hu⟩).ofLp i • (b i : EAQuditSpace Q ι c) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr ⟨u, hu⟩).symm
    have hv_exp : v = ∑ j : Fin K, (b.repr ⟨v, hv⟩).ofLp j • (b j : EAQuditSpace Q ι c) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr ⟨v, hv⟩).symm
    rw [hu_exp, hv_exp, map_sum, inner_sum]
    have h_lhs_term (j : Fin K) :
        inner ℂ (∑ i : Fin K, (b.repr ⟨u, hu⟩).ofLp i • (b i : EAQuditSpace Q ι c))
          (E ((b.repr ⟨v, hv⟩).ofLp j • (b j : EAQuditSpace Q ι c))) =
        star ((b.repr ⟨u, hu⟩).ofLp j) * (b.repr ⟨v, hv⟩).ofLp j * μ := by
      rw [map_smul, inner_smul_right, sum_inner]
      have hsum : ∑ i : Fin K,
          inner ℂ ((b.repr ⟨u, hu⟩).ofLp i • (b i : EAQuditSpace Q ι c))
            (E (b j : EAQuditSpace Q ι c)) =
          star ((b.repr ⟨u, hu⟩).ofLp j) * μ := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, hdiag j]; rfl
        · intro i _ hij
          rw [inner_smul_left]
          have horth_ij : inner ℂ (b i : EAQuditSpace Q ι c) (b j : EAQuditSpace Q ι c) = 0 := by
            simpa only [Submodule.coe_inner] using b.orthonormal.2 hij
          rw [horth _ (b i).2 _ (b j).2 horth_ij, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hsum]
      ring
    simp_rw [h_lhs_term]
    have h_rhs : inner ℂ (∑ i : Fin K, (b.repr ⟨u, hu⟩).ofLp i • (b i : EAQuditSpace Q ι c))
        (∑ j : Fin K, (b.repr ⟨v, hv⟩).ofLp j • (b j : EAQuditSpace Q ι c)) =
        ∑ j : Fin K, star ((b.repr ⟨u, hu⟩).ofLp j) * (b.repr ⟨v, hv⟩).ofLp j := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, sum_inner, Finset.sum_eq_single j]
      · rw [inner_smul_left]
        have hnorm : inner ℂ (b j : EAQuditSpace Q ι c) (b j : EAQuditSpace Q ι c) = 1 := by
          simpa only [Submodule.coe_inner] using b.inner_eq_one j
        rw [hnorm]
        change (b.repr ⟨v, hv⟩).ofLp j * (star ((b.repr ⟨u, hu⟩).ofLp j) * 1) =
          star ((b.repr ⟨u, hu⟩).ofLp j) * (b.repr ⟨v, hv⟩).ofLp j
        ring
      · intro i _ hij
        rw [inner_smul_left]
        have horth_ij : inner ℂ (b i : EAQuditSpace Q ι c) (b j : EAQuditSpace Q ι c) = 0 := by
          simpa only [Submodule.coe_inner] using b.orthonormal.2 hij
        rw [horth_ij, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [h_rhs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Equivalence of Knill–Laflamme and orthogonal-state channel error detection**:
`DetectsChannelErrors t C ↔ DetectsChannelErrorsOrthogonal t C`. -/
theorem detectsChannelErrors_iff_orthogonal (t : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    DetectsChannelErrors t C ↔ DetectsChannelErrorsOrthogonal t C := by
  rw [detectsChannelErrors_def, detectsChannelErrorsOrthogonal_def]
  constructor
  · intro h S hS E hE u hu v hv horth
    obtain ⟨μ, hμ⟩ := h S hS E hE
    rw [hμ u hu v hv, horth, mul_zero]
  · intro h S hS E hE
    exact exists_scalar_of_orthogonal_preserving C E (h S hS E hE)

/-- **Active Knill–Laflamme channel error correction**: a subspace `C` corrects up to `e` channel
qudit errors if for every pair of channel error operators `E₁`, `E₂` each supported on `≤ e`
channel qudits, `⟪E₁ u, E₂ v⟫ = μ₁₂ ⟪u, v⟫` for all `u, v ∈ C`. -/
def CorrectsChannelErrors (e : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) : Prop :=
  ∀ (S₁ S₂ : Finset ι), S₁.card ≤ e → S₂.card ≤ e →
    ∀ E₁ E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c,
      IsChannelSupportedOn S₁ E₁ → IsChannelSupportedOn S₂ E₂ →
        ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C, inner ℂ (E₁ u) (E₂ v) = μ * inner ℂ u v

/-- Defining formula for `CorrectsChannelErrors`. -/
theorem correctsChannelErrors_def (e : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    CorrectsChannelErrors e C ↔
      ∀ (S₁ S₂ : Finset ι), S₁.card ≤ e → S₂.card ≤ e →
        ∀ E₁ E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c,
          IsChannelSupportedOn S₁ E₁ → IsChannelSupportedOn S₂ E₂ →
            ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C, inner ℂ (E₁ u) (E₂ v) = μ * inner ℂ u v :=by rfl

/-- Local matrix unit on `S → Q` lifted to an operator on `EAQuditSpace Q ι c`. -/
def channelMatrixUnitOp [DecidableEq Q] (S : Finset ι)
    (x₀ y₀ : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → Q) :
    EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c :=
  let T := S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩
  eaMatOp <| Matrix.of fun x y ↦
    if (∀ j, j ∉ T → x j = y j) ∧ (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀ then
      1
    else
      0

/-- Definitional characterization of `channelMatrixUnitOp`. -/
theorem channelMatrixUnitOp_def [DecidableEq Q] (S : Finset ι)
    (x₀ y₀ : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → Q) :
    channelMatrixUnitOp (c := c) S x₀ y₀ =
      eaMatOp (Matrix.of fun x y ↦
        if (∀ j, j ∉ S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → x j = y j) ∧
            (fun j : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ ↦ x j.1) = x₀ ∧
            (fun j : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ ↦ y j.1) = y₀ then
          1
        else
          0) := by
  rfl

/-- `channelMatrixUnitOp (c := c) S x₀ y₀` is channel-supported on `S`. -/
theorem isChannelSupportedOn_channelMatrixUnitOp [DecidableEq Q]
    (S : Finset ι) (x₀ y₀ : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → Q) :
    IsChannelSupportedOn S (channelMatrixUnitOp (c := c) S x₀ y₀) := by
  rw [isChannelSupportedOn_def, isRegisterSupportedOn_def]
  let T : Finset (ι ⊕ Fin c) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨fun u v ↦ if u = x₀ ∧ v = y₀ then 1 else 0, fun x y ↦ ?_⟩
  dsimp only [channelMatrixUnitOp]
  rw [eaOpMat_eaMatOp, Matrix.of_apply]
  by_cases h : ∀ j, j ∉ T → x j = y j
  · rw [ite_eq_left h]
    by_cases hab : (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀
    · rw [ite_eq_left ⟨h, hab⟩, ite_eq_left hab]
    · rw [ite_eq_right (fun hc ↦ hab hc.2), ite_eq_right hab]
  · rw [ite_eq_right (fun hc ↦ h hc.1), ite_eq_right h]

/-- Every channel-supported operator on `S` is a linear combination of `channelMatrixUnitOp S`. -/
theorem eq_sum_channelMatrixUnitOp [DecidableEq Q] {S : Finset ι}
    {E : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c} (hE : IsChannelSupportedOn S E) :
    ∃ coeff : (S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → Q) →
        (S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → Q) → ℂ,
      E = ∑ x₀, ∑ y₀, coeff x₀ y₀ • channelMatrixUnitOp (c := c) S x₀ y₀ := by
  rw [isChannelSupportedOn_def, isRegisterSupportedOn_def] at hE
  obtain ⟨Mloc, hM⟩ := hE
  let T : Finset (ι ⊕ Fin c) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨Mloc, ?_⟩
  apply Function.LeftInverse.injective eaMatOp_eaOpMat
  ext x y
  have hlin : eaOpMat (∑ x₀ : T → Q, ∑ y₀ : T → Q,
      Mloc x₀ y₀ • channelMatrixUnitOp (c := c) S x₀ y₀) x y =
      ∑ x₀ : T → Q, ∑ y₀ : T → Q,
        Mloc x₀ y₀ * eaOpMat (channelMatrixUnitOp (c := c) S x₀ y₀) x y := by
    simp only [eaOpMat_apply, LinearMap.sum_apply, LinearMap.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [hlin, hM x y]
  by_cases h : ∀ j, j ∉ T → x j = y j
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single (fun j : T ↦ x j.1)]
    · rw [Finset.sum_eq_single (fun j : T ↦ y j.1)]
      · dsimp only [channelMatrixUnitOp, T] at h ⊢
        rw [eaOpMat_eaMatOp, Matrix.of_apply, ite_eq_left ⟨h, rfl, rfl⟩, mul_one]
      · intro y₀ _ hy₀
        dsimp only [channelMatrixUnitOp]
        rw [eaOpMat_eaMatOp, Matrix.of_apply, ite_eq_right (fun hc ↦ hy₀ hc.2.2.symm), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro x₀ _ hx₀
      refine Finset.sum_eq_zero fun y₀ _ ↦ ?_
      dsimp only [channelMatrixUnitOp]
      rw [eaOpMat_eaMatOp, Matrix.of_apply, ite_eq_right (fun hc ↦ hx₀ hc.2.1.symm), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun x₀ _ ↦ Finset.sum_eq_zero fun y₀ _ ↦ ?_).symm
    dsimp only [channelMatrixUnitOp, T] at h ⊢
    rw [eaOpMat_eaMatOp, Matrix.of_apply, ite_eq_right (fun hc ↦ h hc.1), mul_zero]

/-- If `C` detects all channel errors of weight `≤ 2 * e`, then `C` actively corrects up to `e`
channel errors. -/
theorem DetectsChannelErrors.correctsChannelErrors {e : ℕ}
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (hdet : DetectsChannelErrors (2 * e) C) :
    CorrectsChannelErrors e C := by
  rw [detectsChannelErrors_def] at hdet
  rw [correctsChannelErrors_def]
  intro S₁ S₂ hS₁ hS₂ E₁ E₂ hE₁ hE₂
  let E₁_adj := eaMatOp (eaOpMat E₁)ᴴ
  have hcomp : IsChannelSupportedOn (S₁ ∪ S₂) (E₁_adj.comp E₂) := hE₁.conjTranspose.comp hE₂
  have hcard : (S₁ ∪ S₂).card ≤ 2 * e := (Finset.card_union_le S₁ S₂).trans (by omega)
  obtain ⟨μ, hμ⟩ := hdet (S₁ ∪ S₂) hcard (E₁_adj.comp E₂) hcomp
  refine ⟨μ, fun u hu v hv ↦ ?_⟩
  have hadj : inner ℂ (E₁ u) (E₂ v) = inner ℂ u ((E₁_adj.comp E₂) v) := by
    conv_lhs => rw [← eaMatOp_eaOpMat E₁]
    rw [inner_eaMatOp_left]
    rfl
  rw [hadj, hμ u hu v hv]

private lemma exists_comp_sdiff_eq_channelMatrixUnitOp [DecidableEq Q] {S S₁ : Finset ι}
    (hS₁_sub : S₁ ⊆ S)
    (x₀ y₀ : S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → Q) :
    ∃ E₁ E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c,
      IsChannelSupportedOn S₁ E₁ ∧ IsChannelSupportedOn (S \ S₁) E₂ ∧
      (eaMatOp (eaOpMat E₁)ᴴ).comp E₂ = channelMatrixUnitOp (c := c) S x₀ y₀ := by
  let S₂ := S \ S₁
  have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  let T : Finset (ι ⊕ Fin c) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  let T₁ : Finset (ι ⊕ Fin c) := S₁.map ⟨Sum.inl, Sum.inl_injective⟩
  let T₂ : Finset (ι ⊕ Fin c) := S₂.map ⟨Sum.inl, Sum.inl_injective⟩
  let E₁ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c := eaMatOp <| Matrix.of fun z x ↦
      if (∀ j, j ∉ T₁ → z j = x j) ∧
          (∀ j : T₁, z j.1 = y₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) ∧
          (∀ j : T₁, x j.1 = x₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) then
        1
      else 0
  let E₂ : EAQuditSpace Q ι c →ₗ[ℂ] EAQuditSpace Q ι c := eaMatOp <| Matrix.of fun z y ↦
      if (∀ j, j ∉ T₂ → z j = y j) ∧
          (∀ j : T₂, z j.1 = x₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) ∧
          (∀ j : T₂, y j.1 = y₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) then
        1
      else 0
  have hE₁ : IsChannelSupportedOn S₁ E₁ := by
    rw [isChannelSupportedOn_def, isRegisterSupportedOn_def]
    refine ⟨fun z₁ x₁ ↦
      if (∀ j : T₁, z₁ j = y₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) ∧
          (∀ j : T₁, x₁ j = x₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) then 1 else 0,
      fun z x ↦ ?_⟩
    dsimp only [E₁]; rw [eaOpMat_eaMatOp, Matrix.of_apply]
    by_cases h : ∀ j, j ∉ T₁ → z j = x j
    · rw [ite_eq_left h]
      by_cases hab : (∀ j : T₁, z j.1 = y₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) ∧
          (∀ j : T₁, x j.1 = x₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩)
      · rw [ite_eq_left ⟨h, hab⟩, ite_eq_left hab]
      · rw [ite_eq_right (fun hc ↦ hab hc.2), ite_eq_right hab]
    · rw [ite_eq_right (fun hc ↦ h hc.1), ite_eq_right h]
  have hE₂ : IsChannelSupportedOn S₂ E₂ := by
    rw [isChannelSupportedOn_def, isRegisterSupportedOn_def]
    refine ⟨fun z₂ y₂ ↦
      if (∀ j : T₂, z₂ j = x₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) ∧
          (∀ j : T₂, y₂ j = y₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) then 1
      else 0, fun z y ↦ ?_⟩
    dsimp only [E₂]; rw [eaOpMat_eaMatOp, Matrix.of_apply]
    by_cases h : ∀ j, j ∉ T₂ → z j = y j
    · rw [ite_eq_left h]
      by_cases hab :
          (∀ j : T₂, z j.1 = x₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) ∧
          (∀ j : T₂, y j.1 = y₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩)
      · rw [ite_eq_left ⟨h, hab⟩, ite_eq_left hab]
      · rw [ite_eq_right (fun hc ↦ hab hc.2), ite_eq_right hab]
    · rw [ite_eq_right (fun hc ↦ h hc.1), ite_eq_right h]
  refine ⟨E₁, E₂, hE₁, hE₂, ?_⟩
  apply Function.LeftInverse.injective eaMatOp_eaOpMat
  ext x y
  rw [eaOpMat_comp, eaOpMat_eaMatOp]
  dsimp only [E₁, E₂, channelMatrixUnitOp]
  rw [eaOpMat_eaMatOp, eaOpMat_eaMatOp, eaOpMat_eaMatOp, Matrix.of_apply, Matrix.mul_apply]
  let z_star : (ι ⊕ Fin c) → Q := fun j ↦
    if hj₁ : j ∈ T₁ then y₀ ⟨j, Finset.map_subset_map.mpr hS₁_sub hj₁⟩
    else if hj₂ : j ∈ T₂ then x₀ ⟨j, Finset.map_subset_map.mpr Finset.sdiff_subset hj₂⟩
    else y j
  have hT_iff (j : ι ⊕ Fin c) : j ∈ T ↔ j ∈ T₁ ∨ j ∈ T₂ := by
    dsimp only [T, T₁, T₂]; rw [← hunion, Finset.map_union, Finset.mem_union]
  have hT_disj (j : ι ⊕ Fin c) : ¬ (j ∈ T₁ ∧ j ∈ T₂) := by
    rintro ⟨h₁, h₂⟩
    rcases Finset.mem_map.mp h₁ with ⟨i₁, hi₁, heq₁⟩
    rcases Finset.mem_map.mp h₂ with ⟨i₂, hi₂, heq₂⟩
    exact Finset.disjoint_left.mp hdisj hi₁ (Sum.inl.inj (heq₁.trans heq₂.symm) ▸ hi₂)
  rw [Finset.sum_eq_single z_star]
  · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
    by_cases hrhs : (∀ j, j ∉ T → x j = y j) ∧
        (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀
    · rcases hrhs with ⟨hout, hx_eq, hy_eq⟩
      have hc1 : (∀ j, j ∉ T₁ → z_star j = x j) ∧
          (∀ j : T₁, z_star j.1 = y₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) ∧
          (∀ j : T₁, x j.1 = x₀ ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩) := by
        refine ⟨fun j hj₁ ↦ ?_, fun j ↦ by simp [z_star, j.2],
          fun j ↦ congrFun hx_eq ⟨j.1, Finset.map_subset_map.mpr hS₁_sub j.2⟩⟩
        by_cases hj₂ : j ∈ T₂
        · simp only [z_star, hj₁, hj₂, ↓reduceDIte]
          exact (congrFun hx_eq ⟨j, Finset.map_subset_map.mpr Finset.sdiff_subset hj₂⟩).symm
        · simp only [z_star, hj₁, hj₂, ↓reduceDIte]
          exact (hout j fun hjT ↦ (hT_iff j).mp hjT |>.elim hj₁ hj₂).symm
      have hc2 : (∀ j, j ∉ T₂ → z_star j = y j) ∧
          (∀ j : T₂, z_star j.1 = x₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) ∧
          (∀ j : T₂, y j.1 = y₀ ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩) := by
        refine ⟨fun j hj₂ ↦ ?_, fun j ↦ ?_,
          fun j ↦ congrFun hy_eq ⟨j.1, Finset.map_subset_map.mpr Finset.sdiff_subset j.2⟩⟩
        · by_cases hj₁ : j ∈ T₁
          · simp only [z_star, hj₁, ↓reduceDIte]
            exact (congrFun hy_eq ⟨j, Finset.map_subset_map.mpr hS₁_sub hj₁⟩).symm
          · simp [z_star, hj₁, hj₂]
        · have hj₁ : j.1 ∉ T₁ := fun h₁ ↦ hT_disj j.1 ⟨h₁, j.2⟩
          simp [z_star, hj₁, j.2]
      have hrhs' : (∀ j, j ∉ S.map ⟨(Sum.inl : ι → ι ⊕ Fin c), Sum.inl_injective⟩ → x j = y j) ∧
          (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀ := ⟨hout, hx_eq, hy_eq⟩
      rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hrhs', mul_one]
    · dsimp only [T] at hrhs ⊢
      rw [ite_eq_right hrhs]
      by_contra hnz
      rcases mul_ne_zero_iff.mp hnz with ⟨h1_nz, h2_nz⟩
      have hite {P : Prop} [Decidable P] (h : (if P then (1 : ℂ) else 0) ≠ 0) : P := by
        by_contra hc; rw [ite_eq_right hc] at h; exact h rfl
      have hc1 := hite h1_nz; have hc2 := hite h2_nz
      apply hrhs
      refine ⟨fun j hjT ↦ (hc1.1 j (fun h₁ ↦ hjT ((hT_iff j).mpr (Or.inl h₁)))).symm.trans
        (hc2.1 j (fun h₂ ↦ hjT ((hT_iff j).mpr (Or.inr h₂)))), ?_, ?_⟩
      · ext ⟨j, hjT⟩
        rcases (hT_iff j).mp hjT with hj₁ | hj₂
        · exact hc1.2.2 ⟨j, hj₁⟩
        · exact (hc1.1 j (fun h₁ ↦ hT_disj j ⟨h₁, hj₂⟩)).symm.trans (hc2.2.1 ⟨j, hj₂⟩)
      · ext ⟨j, hjT⟩
        rcases (hT_iff j).mp hjT with hj₁ | hj₂
        · exact (hc2.1 j (fun h₂ ↦ hT_disj j ⟨hj₁, h₂⟩)).symm.trans (hc1.2.1 ⟨j, hj₁⟩)
        · exact hc2.2.2 ⟨j, hj₂⟩
  · intro z _ hz_ne
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
    by_contra hnz
    rcases mul_ne_zero_iff.mp hnz with ⟨h1_nz, h2_nz⟩
    have hite {P : Prop} [Decidable P] (h : (if P then (1 : ℂ) else 0) ≠ 0) : P := by
      by_contra hc; rw [ite_eq_right hc] at h; exact h rfl
    have hc1 := hite h1_nz; have hc2 := hite h2_nz
    apply hz_ne; ext j
    by_cases hj₁ : j ∈ T₁
    · simp [z_star, hj₁, hc1.2.1 ⟨j, hj₁⟩]
    · by_cases hj₂ : j ∈ T₂
      · simp [z_star, hj₁, hj₂, hc2.2.1 ⟨j, hj₂⟩]
      · simp [z_star, hj₁, hj₂, hc2.1 j hj₂]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Equivalence of `(2 * e)`-error detection and `e`-error correction** for EAQECCs. -/
theorem detectsChannelErrors_two_mul_iff_correctsChannelErrors (e : ℕ)
    (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    DetectsChannelErrors (2 * e) C ↔ CorrectsChannelErrors e C := by
  let _ : DecidableEq Q := Classical.typeDecidableEq Q
  refine ⟨DetectsChannelErrors.correctsChannelErrors, fun hcorr ↦ ?_⟩
  rw [detectsChannelErrors_def]
  rw [correctsChannelErrors_def] at hcorr
  intro S hS E hE
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ :=
    Finset.exists_subset_card_eq (s := S) (n := min S.card e) (Nat.min_le_left _ _)
  have hS₁_le : S₁.card ≤ e := hS₁_card.trans_le (Nat.min_le_right _ _)
  have hS₂_le : (S \ S₁).card ≤ e := by
    have hcard_sdiff : (S \ S₁).card = S.card - S₁.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub]
    omega
  let T : Finset (ι ⊕ Fin c) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  have hunit (x₀ y₀ : T → Q) :
      ∃ μ : ℂ, ∀ u ∈ C, ∀ v ∈ C,
        inner ℂ u (channelMatrixUnitOp (c := c) S x₀ y₀ v) = μ * inner ℂ u v := by
    obtain ⟨E₁, E₂, hE₁, hE₂, hprod_eq⟩ :=
      exists_comp_sdiff_eq_channelMatrixUnitOp (c := c) hS₁_sub x₀ y₀
    obtain ⟨μ, hμ⟩ := hcorr S₁ (S \ S₁) hS₁_le hS₂_le E₁ E₂ hE₁ hE₂
    refine ⟨μ, fun u hu v hv ↦ ?_⟩
    rw [← hprod_eq]
    have hadj : inner ℂ u (((eaMatOp (eaOpMat E₁)ᴴ).comp E₂) v) = inner ℂ (E₁ u) (E₂ v) := by
      conv_rhs => rw [← eaMatOp_eaOpMat E₁]
      rw [inner_eaMatOp_left]; rfl
    rw [hadj, hμ u hu v hv]
  obtain ⟨coeff, rfl⟩ := eq_sum_channelMatrixUnitOp hE
  choose μ_fn hμ_fn using hunit
  refine ⟨∑ x₀ : T → Q, ∑ y₀ : T → Q, coeff x₀ y₀ * μ_fn x₀ y₀, fun u hu v hv ↦ ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [hμ_fn x₀ y₀ u hu v hv, mul_assoc]

/-- **`[[n, k, d; c]]_q` Entanglement-Assisted Quantum Error-Correcting Code (`IsEAQECC`)**: a
`ℂ`-subspace `C ≤ EAQuditSpace Q ι c` over a finite alphabet `Q` (`1 < |Q|`) on `n = |ι|` noisy
channel qudits assisted by `c` noiseless ebits `Fin c`, having dimension `|Q| ^ k`, positive
minimum distance `d ≥ 1`, and detecting all channel errors of weight `≤ d - 1`. -/
def IsEAQECC (n k d c : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) : Prop := 1 < Fintype.card Q ∧
    Fintype.card ι = n ∧
    1 ≤ d ∧
    Module.finrank ℂ C = (Fintype.card Q) ^ k ∧
    DetectsChannelErrors (d - 1) C

/-- Defining conjunction for `IsEAQECC`. -/
theorem isEAQECC_def (n k d c : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    IsEAQECC n k d c C ↔
      1 < Fintype.card Q ∧
        Fintype.card ι = n ∧
        1 ≤ d ∧
        Module.finrank ℂ C = (Fintype.card Q) ^ k ∧
        DetectsChannelErrors (d - 1) C :=by rfl

/-- Every `[[n, k, d; c]]_q` EAQECC actively corrects up to `(d - 1) / 2` channel qudit errors. -/
theorem IsEAQECC.correctsChannelErrors {n k d c : ℕ}
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (hC : IsEAQECC n k d c C) :
    CorrectsChannelErrors ((d - 1) / 2) C :=
  ((isEAQECC_def n k d c C).mp hC).2.2.2.2.mono (Nat.mul_div_le (d - 1) 2) |>.correctsChannelErrors

/-- Every `[[n, k, d; c]]_q` EAQECC is a nonzero subspace (`C ≠ ⊥`). -/
theorem IsEAQECC.ne_bot {n k d c : ℕ}
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (hC : IsEAQECC n k d c C) :
    C ≠ ⊥ := by
  obtain ⟨hq, _, _, hdim, _⟩ := (isEAQECC_def n k d c C).mp hC
  intro hbot
  rw [hbot, finrank_bot] at hdim
  have hpos : 0 < (Fintype.card Q) ^ k := Nat.pow_pos (by omega)
  omega

/-- **`[[n, k, d; c]]_q` MDS Entanglement-Assisted Quantum Error-Correcting Code (`IsMDSEAQECC`)**:
an `[[n, k, d; c]]_q` EAQECC in the Quantum Singleton Bound regime `2 * (d - 1) ≤ n` (i.e.,
`d ≤ (n + 2) / 2`) attaining equality `k + 2 * (d - 1) = n + c`. -/
def IsMDSEAQECC (n k d c : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) : Prop :=
  IsEAQECC n k d c C ∧ 2 * (d - 1) ≤ n ∧ k + 2 * (d - 1) = n + c

/-- Defining conjunction for `IsMDSEAQECC`. -/
theorem isMDSEAQECC_def (n k d c : ℕ) (C : Submodule ℂ (EAQuditSpace Q ι c)) :
    IsMDSEAQECC n k d c C ↔
      IsEAQECC n k d c C ∧ 2 * (d - 1) ≤ n ∧ k + 2 * (d - 1) = n + c :=by rfl

/-- Projection from `IsMDSEAQECC` to `IsEAQECC`. -/
theorem IsMDSEAQECC.isEAQECC {n k d c : ℕ}
    {C : Submodule ℂ (EAQuditSpace Q ι c)} (h : IsMDSEAQECC n k d c C) :
    IsEAQECC n k d c C := ((isMDSEAQECC_def n k d c C).mp h).1

end EAQECCDefs

end EntanglementAssisted

end
