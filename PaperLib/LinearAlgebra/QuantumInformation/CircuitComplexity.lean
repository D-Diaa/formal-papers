module

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates

/-!
# Multi-Qubit Hadamard, Elementary Gate Circuits, Parallel Depth, and Register Embedding

This module develops multi-qubit single-site Hadamard unitaries, multi-controlled-$Z$ operators,
an elementary quantum gate set `{H, Z, X, CX, CCX}` with gate counts, reversal semantics, greedy
parallel depth, classical permutation semantics, and injective register embeddings on
`QubitSpace n`.

## Main declarations

- `QuantumInformation.hadamardOp`, `QuantumInformation.multiControlledZ`,
  `QuantumInformation.qubitSpace_linearIsometryEquiv_ext_ket`,
  `QuantumInformation.hadamardOp_trans_pauliXLinearIsometryEquiv_trans_hadamardOp`,
  `QuantumInformation.hadamardOp_trans_multiControlledX_trans_hadamardOp`.
- `QuantumInformation.ElementaryGate`, `QuantumInformation.elemGateSupport`,
  `QuantumInformation.elemGateUnitary`, `QuantumInformation.elemCircuitUnitary`,
  `QuantumInformation.elemCircuitUnitary_reverse`, `QuantumInformation.elemCountH`,
  `QuantumInformation.elemCountZ`, `QuantumInformation.elemCountX`,
  `QuantumInformation.elemCountCX`, `QuantumInformation.elemCountToffoli`,
  `QuantumInformation.elemCircuitDepth`, `QuantumInformation.elemGateIsClassical`,
  `QuantumInformation.elemCircuitIsClassical`, `QuantumInformation.elemGateEquiv`,
  `QuantumInformation.elemCircuitEquiv`, `QuantumInformation.elemCircuitEquiv_reverse`.
- `QuantumInformation.embedElemGate`, `QuantumInformation.embedElemCircuit`,
  `QuantumInformation.restrictSlice`, `QuantumInformation.elemCircuitUnitary_embedElemCircuit`.

## References

- A. Barenco, C. H. Bennett, R. Cleve, D. P. DiVincenzo, N. Margolus, P. Shor, T. Sleator,
  J. A. Smolin, and H. Weinfurter, *Elementary gates for quantum computation*, Phys. Rev. A **52**
  (1995), 3457–3467.
-/

public section

open scoped BigOperators InnerProductSpace

namespace QuantumInformation

section HadamardAndMultiControlledZ

private lemma inv_sqrt2_mul_self :
    ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
  rw [div_mul_div_comm, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹ ^ 2) = (1 / 2 : ℂ) := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma update_update_ne {n : ℕ} (x : Fin n → Bool) (t : Fin n) (a b : Bool) :
    Function.update (Function.update x t a) t b = Function.update x t b := by
  ext j; by_cases h : j = t <;> simp [h]

private lemma update_bitFlip {n : ℕ} (t : Fin n) (x : Fin n → Bool) (b : Bool) :
    Function.update (bitFlip t x) t b = Function.update x t b := by
  ext j; by_cases h : j = t <;> simp [bitFlip_apply, h]

private lemma update_eq_self {n : ℕ} {x : Fin n → Bool} {t : Fin n} {b : Bool} (h : x t = b) :
    Function.update x t b = x := by
  ext j; by_cases hj : j = t <;> simp [hj, h]

private lemma update_eq_bitFlip {n : ℕ} {x : Fin n → Bool} {t : Fin n} {b : Bool}
    (h : x t = !b) : Function.update x t b = bitFlip t x := by
  ext j; by_cases hj : j = t <;> simp [bitFlip_apply, hj, h]

private noncomputable def hadamardFun {n : ℕ} (t : Fin n) (ψ : QubitSpace n) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ ((1 : ℂ) / (Real.sqrt 2 : ℂ)) *
    (ψ.ofLp (Function.update x t false) +
      (bitSpin (x t) : ℂ) * ψ.ofLp (Function.update x t true))

private lemma hadamardFun_involutive {n : ℕ} (t : Fin n) (ψ : QubitSpace n) :
    hadamardFun t (hadamardFun t ψ) = ψ := by
  ext x
  simp only [hadamardFun, update_update_ne, Function.update_apply, ↓reduceIte]
  cases hx : x t <;>
    · rw [← update_eq_self hx]
      simp only [update_update_ne, bitSpin_false, bitSpin_true, Complex.ofReal_one,
        Complex.ofReal_neg]
      ring_nf; rw [inv_sqrt2_sq]; ring

private lemma hadamardFun_inner {n : ℕ} (t : Fin n) (ψ φ : QubitSpace n) :
    ⟪hadamardFun t ψ, φ⟫_ℂ = ⟪ψ, hadamardFun t φ⟫_ℂ := by
  have h2 : (2 : ℂ) * ⟪hadamardFun t ψ, φ⟫_ℂ = (2 : ℂ) * ⟪ψ, hadamardFun t φ⟫_ℂ := by
    have hsum : ∀ f : (Fin n → Bool) → ℂ, (2 : ℂ) * ∑ x, f x = ∑ x, (f x + f (bitFlip t x)) :=
      fun f ↦ by
        have hs := Fintype.sum_equiv (bitFlipEquiv t) (fun x ↦ f (bitFlip t x)) f fun _ ↦ rfl
        rw [Finset.sum_add_distrib, hs, two_mul]
    simp only [PiLp.inner_apply, RCLike.inner_apply]; rw [hsum, hsum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hadamardFun, update_bitFlip, bitFlip_same, bitSpin_not, Complex.ofReal_neg,
      map_mul, map_add, Complex.conj_ofReal, map_div₀, map_one]
    cases hx : x t
    · rw [update_eq_self hx, update_eq_bitFlip (show x t = !true by simp [hx])]; simp; ring
    · rw [update_eq_bitFlip (show x t = !false by simp [hx]), update_eq_self hx]; simp; ring
  exact mul_left_cancel₀ two_ne_zero h2

private lemma hadamardFun_norm {n : ℕ} (t : Fin n) (ψ : QubitSpace n) :
    ‖hadamardFun t ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hadamardFun_inner, hadamardFun_involutive,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Single-qubit Hadamard unitary operator $H_t$ acting on qubit $t$ of `QubitSpace n`. -/
noncomputable def hadamardOp {n : ℕ} (t : Fin n) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toFun := hadamardFun t
  map_add' _ _ := by ext x; simp only [hadamardFun, PiLp.add_apply]; ring
  map_smul' _ _ := by
    ext x; simp only [hadamardFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun := hadamardFun t
  left_inv := hadamardFun_involutive t
  right_inv := hadamardFun_involutive t
  norm_map' := hadamardFun_norm t

/-- Definitional expansion of `hadamardOp`. -/
lemma hadamardOp_def {n : ℕ} (t : Fin n) (ψ : QubitSpace n) :
    hadamardOp t ψ = WithLp.toLp 2 fun x ↦ ((1 : ℂ) / (Real.sqrt 2 : ℂ)) *
      (ψ.ofLp (Function.update x t false) +
        (bitSpin (x t) : ℂ) * ψ.ofLp (Function.update x t true)) := by rfl

@[simp, grind =] lemma hadamardOp_apply {n : ℕ} (t : Fin n) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (hadamardOp t ψ).ofLp x = ((1 : ℂ) / (Real.sqrt 2 : ℂ)) *
      (ψ.ofLp (Function.update x t false) +
        (bitSpin (x t) : ℂ) * ψ.ofLp (Function.update x t true)) := by rfl

@[simp] lemma hadamardOp_symm {n : ℕ} (t : Fin n) : (hadamardOp t).symm = hadamardOp t := by rfl

@[simp] lemma hadamardOp_apply_self {n : ℕ} (t : Fin n) (ψ : QubitSpace n) :
    hadamardOp t (hadamardOp t ψ) = ψ := hadamardFun_involutive t ψ

@[simp] lemma hadamardOp_comp_self {n : ℕ} (t : Fin n) :
    (hadamardOp t).trans (hadamardOp t) = LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  ext ψ; simp

/-- Action of `hadamardOp t` on a computational basis ket $|x\rangle$. -/
lemma hadamardOp_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    hadamardOp t (ket x) = ((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
      (ket (Function.update x t false) +
        (bitSpin (x t) : ℂ) • ket (Function.update x t true)) := by
  ext y
  simp only [hadamardOp_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  by_cases hxy : ∀ j ≠ t, y j = x j
  · have h1 : ∀ b, (Function.update y t b = x ↔ b = x t) := fun b ↦
      ⟨fun h ↦ by simpa using congrFun h t, fun h ↦ by
        ext j; by_cases hj : j = t <;> simp [hj, h, hxy]⟩
    have h2 : ∀ b, (y = Function.update x t b ↔ y t = b) := fun b ↦
      ⟨fun h ↦ by simpa using congrFun h t, fun h ↦ by
        ext j; by_cases hj : j = t <;> simp [hj, h, hxy]⟩
    simp only [h1, h2]; cases x t <;> cases y t <;> simp
  · push Not at hxy; obtain ⟨j, hjt, hjne⟩ := hxy
    have hn1 : ∀ b, Function.update y t b ≠ x :=
      fun b h ↦ hjne (by simpa [Function.update_of_ne hjt] using congrFun h j)
    have hn2 : ∀ b, y ≠ Function.update x t b :=
      fun b h ↦ hjne (by simpa [Function.update_of_ne hjt] using congrFun h j)
    simp [hn1, hn2]

lemma pauliXLinearIsometryEquiv_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    pauliXLinearIsometryEquiv t (ket x) = ket (bitFlip t x) := by
  simp [pauliXOp_ket]

lemma pauliZLinearIsometryEquiv_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    pauliZLinearIsometryEquiv t (ket x) = (bitSpin (x t) : ℂ) • ket x := by
  simp [pauliZOp_ket]

private lemma mczDiag_involutive {n : ℕ} (C : Finset (Fin n)) :
    Function.Involutive (diagBasisOp fun x ↦ if ∀ c ∈ C, x c = true then (-1 : ℝ) else 1) := by
  intro ψ; ext x; simp only [diagBasisOp_apply]; split_ifs <;> simp

private lemma mczDiag_norm {n : ℕ} (C : Finset (Fin n)) (ψ : QubitSpace n) :
    ‖diagBasisOp (fun x ↦ if ∀ c ∈ C, x c = true then (-1 : ℝ) else 1) ψ‖ = ‖ψ‖ := by
  have hsym := isSymmetric_diagBasisOp
    (fun x : Fin n → Bool ↦ if ∀ c ∈ C, x c = true then (-1 : ℝ) else 1)
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← hsym _ ψ, mczDiag_involutive C ψ,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Multi-qubit controlled-$Z$ unitary on `QubitSpace n`, applying $-1$ to $|x\rangle$ iff
$x_c = \mathrm{true}$ for all $c \in C$. -/
noncomputable def multiControlledZ {n : ℕ} (C : Finset (Fin n)) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv := LinearEquiv.ofInvolutive
    (diagBasisOp fun x ↦ if ∀ c ∈ C, x c = true then (-1 : ℝ) else 1) (mczDiag_involutive C)
  norm_map' := mczDiag_norm C

/-- Definitional expansion of `multiControlledZ`. -/
lemma multiControlledZ_def {n : ℕ} (C : Finset (Fin n)) (ψ : QubitSpace n) :
    multiControlledZ C ψ =
      diagBasisOp (fun x ↦ if ∀ c ∈ C, x c = true then (-1 : ℝ) else 1) ψ := by rfl

@[simp, grind =] lemma multiControlledZ_apply {n : ℕ} (C : Finset (Fin n)) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (multiControlledZ C ψ).ofLp x =
      (if ∀ c ∈ C, x c = true then (-1 : ℂ) else 1) * ψ.ofLp x := by
  rw [multiControlledZ_def, diagBasisOp_apply]; split_ifs <;> simp

@[simp] lemma multiControlledZ_symm {n : ℕ} (C : Finset (Fin n)) :
    (multiControlledZ C).symm = multiControlledZ C := by rfl

@[simp] lemma multiControlledZ_apply_self {n : ℕ} (C : Finset (Fin n)) (ψ : QubitSpace n) :
    multiControlledZ C (multiControlledZ C ψ) = ψ := mczDiag_involutive C ψ

@[simp] lemma multiControlledZ_comp_self {n : ℕ} (C : Finset (Fin n)) :
    (multiControlledZ C).trans (multiControlledZ C) =
      LinearIsometryEquiv.refl ℂ (QubitSpace n) := by ext ψ; simp

@[simp, grind =] lemma multiControlledZ_ket {n : ℕ} (C : Finset (Fin n)) (x : Fin n → Bool) :
    multiControlledZ C (ket x) =
      (if ∀ c ∈ C, x c = true then (-1 : ℂ) else 1) • ket x := by
  ext y
  simp only [multiControlledZ_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

@[simp] lemma multiControlledZ_singleton {n : ℕ} (t : Fin n) :
    multiControlledZ ({t} : Finset (Fin n)) = pauliZLinearIsometryEquiv t := by
  ext ψ x; cases hx : x t <;> simp [hx]

/-- Extensionality of linear isometry equivalences on `QubitSpace n` via basis kets. -/
theorem qubitSpace_linearIsometryEquiv_ext_ket {n : ℕ}
    {U V : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n}
    (h : ∀ x : Fin n → Bool, U (ket x) = V (ket x)) : U = V := by
  ext ψ y
  have hsum : ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by ext z; simp [ket_apply]
  calc (U ψ).ofLp y = (U (∑ x : Fin n → Bool, ψ.ofLp x • ket x)).ofLp y := by rw [← hsum]
    _ = (∑ x : Fin n → Bool, ψ.ofLp x • V (ket x)).ofLp y := by simp only [map_sum, map_smul, h]
    _ = (V (∑ x : Fin n → Bool, ψ.ofLp x • ket x)).ofLp y := by simp only [map_sum, map_smul]
    _ = (V ψ).ofLp y := by rw [← hsum]

/-- Conjugating a multi-controlled-$X$ gate (positive controls `pos`, target `t ∉ pos`) by
`hadamardOp t` yields `multiControlledZ (insert t pos)`. -/
theorem hadamardOp_trans_multiControlledX_trans_hadamardOp {n : ℕ} {pos : Finset (Fin n)}
    {t : Fin n} (hp : t ∉ pos) :
    (hadamardOp t).trans ((multiControlledX (pos := pos) (neg := ∅) hp
      (Finset.notMem_empty t)).trans (hadamardOp t)) = multiControlledZ (insert t pos) := by
  refine qubitSpace_linearIsometryEquiv_ext_ket fun x ↦ ?_
  simp only [LinearIsometryEquiv.trans_apply, multiControlledZ_ket]
  have hctrl : ∀ b, ctrlCond pos ∅ (Function.update x t b) = decide (∀ c ∈ pos, x c = true) :=
    fun b ↦ by
      simp only [ctrlCond_def, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      congr 1; refine propext (forall₂_congr fun c hc ↦ ?_)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hp)]
  by_cases hpos : ∀ c ∈ pos, x c = true
  · have hbf : bitFlip t (Function.update x t false) = Function.update x t true := by
      ext j; by_cases h : j = t <;> simp [bitFlip_apply, h]
    have hbt : bitFlip t (Function.update x t true) = Function.update x t false := by
      ext j; by_cases h : j = t <;> simp [bitFlip_apply, h]
    rw [hadamardOp_ket]
    simp only [map_smul, map_add, multiControlledX_ket, ctrlFlipEquiv_apply, hctrl,
      decide_eq_true hpos, ite_true, hbf, hbt]
    rw [hadamardOp_ket, hadamardOp_ket]
    simp only [update_update_ne, Function.update_self, bitSpin_true, bitSpin_false]
    cases hx : x t
    · have hcond : ¬ ∀ c ∈ insert t pos, x c = true := fun h ↦ by
        have := h t (Finset.mem_insert_self t pos); simp [hx] at this
      simp only [hcond, ↓reduceIte, bitSpin_false, Complex.ofReal_one, Complex.ofReal_neg]
      rw [← update_eq_self hx]; simp only [update_update_ne]
      ext z; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring_nf; rw [inv_sqrt2_sq]; ring
    · have hcond : ∀ c ∈ insert t pos, x c = true := fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact hx
        · exact hpos c hc'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      simp only [bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one]
      rw [← update_eq_self hx]; simp only [update_update_ne]
      ext z; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring_nf; rw [inv_sqrt2_sq]; ring
  · have hins : ¬ ∀ c ∈ insert t pos, x c = true :=
      fun h ↦ hpos fun c hc ↦ h c (Finset.mem_insert_of_mem hc)
    simp only [hins, ↓reduceIte, one_smul]
    have hmid : multiControlledX (pos := pos) (neg := ∅) hp (Finset.notMem_empty t)
        (hadamardOp t (ket x)) = hadamardOp t (ket x) := by
      rw [hadamardOp_ket, map_smul, map_add, map_smul, multiControlledX_ket, multiControlledX_ket,
        ctrlFlipEquiv_apply, ctrlFlipEquiv_apply, hctrl, hctrl, decide_eq_false hpos]; simp
    rw [hmid, hadamardOp_apply_self]

/-- Conjugating $X_t$ by $H_t$ yields $Z_t$: $H_t X_t H_t = Z_t$. -/
theorem hadamardOp_trans_pauliXLinearIsometryEquiv_trans_hadamardOp {n : ℕ} (t : Fin n) :
    (hadamardOp t).trans ((pauliXLinearIsometryEquiv t).trans (hadamardOp t)) =
      pauliZLinearIsometryEquiv t := by
  have hx : pauliXLinearIsometryEquiv t =
      multiControlledX (pos := ∅) (neg := ∅) (Finset.notMem_empty t) (Finset.notMem_empty t) :=
    qubitSpace_linearIsometryEquiv_ext_ket fun x ↦ by simp [pauliXOp_ket, ctrlCond_def]
  rw [hx, hadamardOp_trans_multiControlledX_trans_hadamardOp (Finset.notMem_empty t)]; simp

end HadamardAndMultiControlledZ

section ElementaryGatesAndDepth

/-- Elementary universal quantum gate set `{H, Z, X, CX, CCX}` on $n$ qubits. -/
inductive ElementaryGate (n : ℕ) : Type
  /-- Single-qubit Hadamard gate $H_t$. -/
  | h (t : Fin n) : ElementaryGate n
  /-- Single-qubit Pauli-$Z$ gate $Z_t$. -/
  | z (t : Fin n) : ElementaryGate n
  /-- Single-qubit Pauli-$X$ gate $X_t$. -/
  | x (t : Fin n) : ElementaryGate n
  /-- Controlled-NOT gate $\mathrm{CX}_{c, t}$ with $c \ne t$. -/
  | cx (c t : Fin n) (hc : c ≠ t) : ElementaryGate n
  /-- Three-qubit Toffoli gate $\mathrm{CCX}_{c_1, c_2, t}$ with $c_1, c_2 \ne t$. -/
  | toffoli (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) : ElementaryGate n

/-- Qubit support set of an `ElementaryGate n`. -/
def elemGateSupport {n : ℕ} : ElementaryGate n → Finset (Fin n)
  | .h t | .z t | .x t => {t}
  | .cx c t _ => {c, t}
  | .toffoli c₁ c₂ t _ _ => {c₁, c₂, t}

lemma elemGateSupport_def {n : ℕ} (g : ElementaryGate n) :
    elemGateSupport g = match g with
      | .h t | .z t | .x t => {t} | .cx c t _ => {c, t}
      | .toffoli c₁ c₂ t _ _ => {c₁, c₂, t} := by cases g <;> rfl

@[simp, grind =] lemma elemGateSupport_h {n : ℕ} (t : Fin n) :
    elemGateSupport (ElementaryGate.h t) = {t} := by rfl

@[simp, grind =] lemma elemGateSupport_z {n : ℕ} (t : Fin n) :
    elemGateSupport (ElementaryGate.z t) = {t} := by rfl

@[simp, grind =] lemma elemGateSupport_x {n : ℕ} (t : Fin n) :
    elemGateSupport (ElementaryGate.x t) = {t} := by rfl

@[simp, grind =] lemma elemGateSupport_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t) :
    elemGateSupport (ElementaryGate.cx c t hc) = {c, t} := by rfl

@[simp, grind =] lemma elemGateSupport_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    elemGateSupport (ElementaryGate.toffoli c₁ c₂ t h₁ h₂) = {c₁, c₂, t} := by rfl

lemma elemGateSupport_nonempty {n : ℕ} (g : ElementaryGate n) :
    (elemGateSupport g).Nonempty := by cases g <;> simp

/-- Unitary operator on `QubitSpace n` associated with an `ElementaryGate n`. -/
noncomputable def elemGateUnitary {n : ℕ} : ElementaryGate n → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | .h t => hadamardOp t
  | .z t => pauliZLinearIsometryEquiv t
  | .x t => pauliXLinearIsometryEquiv t
  | .cx _ _ hc => cnotOp hc
  | .toffoli _ _ _ h₁ h₂ => toffoliOp h₁ h₂

lemma elemGateUnitary_def {n : ℕ} (g : ElementaryGate n) :
    elemGateUnitary g = match g with
      | .h t => hadamardOp t | .z t => pauliZLinearIsometryEquiv t
      | .x t => pauliXLinearIsometryEquiv t | .cx _ _ hc => cnotOp hc
      | .toffoli _ _ _ h₁ h₂ => toffoliOp h₁ h₂ := by cases g <;> rfl

@[simp, grind =] lemma elemGateUnitary_h {n : ℕ} (t : Fin n) :
    elemGateUnitary (ElementaryGate.h t) = hadamardOp t := by rfl

@[simp, grind =] lemma elemGateUnitary_z {n : ℕ} (t : Fin n) :
    elemGateUnitary (ElementaryGate.z t) = pauliZLinearIsometryEquiv t := by rfl

@[simp, grind =] lemma elemGateUnitary_x {n : ℕ} (t : Fin n) :
    elemGateUnitary (ElementaryGate.x t) = pauliXLinearIsometryEquiv t := by rfl

@[simp, grind =] lemma elemGateUnitary_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t) :
    elemGateUnitary (ElementaryGate.cx c t hc) = cnotOp hc := by rfl

@[simp, grind =] lemma elemGateUnitary_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    elemGateUnitary (ElementaryGate.toffoli c₁ c₂ t h₁ h₂) = toffoliOp h₁ h₂ := by rfl

@[simp] lemma elemGateUnitary_symm {n : ℕ} (g : ElementaryGate n) :
    (elemGateUnitary g).symm = elemGateUnitary g := by
  cases g with
  | h _ | z _ | x _ => simp
  | cx _ _ hc => rw [elemGateUnitary_cx, cnotOp_def, multiControlledX_symm]
  | toffoli _ _ _ h₁ h₂ => rw [elemGateUnitary_toffoli, toffoliOp_def, multiControlledX_symm]

@[simp] lemma elemGateUnitary_comp_self {n : ℕ} (g : ElementaryGate n) :
    (elemGateUnitary g).trans (elemGateUnitary g) =
      LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  simpa using (elemGateUnitary g).apply_symm_apply ψ

/-- Left-to-right unitary composition of a circuit `List (ElementaryGate n)` on `QubitSpace n`. -/
noncomputable def elemCircuitUnitary {n : ℕ} :
    List (ElementaryGate n) → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | [] => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | g :: gs => (elemGateUnitary g).trans (elemCircuitUnitary gs)

lemma elemCircuitUnitary_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitUnitary gs = match gs with
      | [] => LinearIsometryEquiv.refl ℂ (QubitSpace n)
      | g :: gs => (elemGateUnitary g).trans (elemCircuitUnitary gs) := by cases gs <;> rfl

@[simp] lemma elemCircuitUnitary_nil (n : ℕ) :
    elemCircuitUnitary ([] : List (ElementaryGate n)) =
      LinearIsometryEquiv.refl ℂ (QubitSpace n) := by rfl

@[simp] lemma elemCircuitUnitary_cons {n : ℕ} (g : ElementaryGate n)
    (gs : List (ElementaryGate n)) :
    elemCircuitUnitary (g :: gs) = (elemGateUnitary g).trans (elemCircuitUnitary gs) := by rfl

@[simp] lemma elemCircuitUnitary_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCircuitUnitary (gs₁ ++ gs₂) =
      (elemCircuitUnitary gs₁).trans (elemCircuitUnitary gs₂) := by
  induction gs₁ with | nil => ext ψ; simp | cons g gs₁ ih => simp [ih]; rfl

lemma elemCircuitUnitary_append_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    (elemCircuitUnitary gs).trans (elemCircuitUnitary gs.reverse) =
      LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  induction gs with
  | nil => ext ψ; simp
  | cons g gs ih =>
    refine LinearIsometryEquiv.ext fun ψ ↦ ?_
    simp only [List.reverse_cons, elemCircuitUnitary_cons, elemCircuitUnitary_append,
      LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq]
    have hmid := congrArg (fun U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n ↦ U (elemGateUnitary g ψ)) ih
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq] at hmid
    rw [hmid]; simpa using (elemGateUnitary g).apply_symm_apply ψ

@[simp] lemma elemCircuitUnitary_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitUnitary gs.reverse = (elemCircuitUnitary gs).symm := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, elemCircuitUnitary_append, elemCircuitUnitary_cons,
      elemCircuitUnitary_nil, LinearIsometryEquiv.trans_refl, ih, LinearIsometryEquiv.symm_trans]
    rw [elemGateUnitary_symm]

/-- Number of Hadamard gates in a circuit. -/
def elemCountH {n : ℕ} : List (ElementaryGate n) → ℕ
  | [] => 0 | .h _ :: gs => elemCountH gs + 1 | _ :: gs => elemCountH gs

/-- Number of Pauli-$Z$ gates in a circuit. -/
def elemCountZ {n : ℕ} : List (ElementaryGate n) → ℕ
  | [] => 0 | .z _ :: gs => elemCountZ gs + 1 | _ :: gs => elemCountZ gs

/-- Number of Pauli-$X$ gates in a circuit. -/
def elemCountX {n : ℕ} : List (ElementaryGate n) → ℕ
  | [] => 0 | .x _ :: gs => elemCountX gs + 1 | _ :: gs => elemCountX gs

/-- Number of $\mathrm{CX}$ gates in a circuit. -/
def elemCountCX {n : ℕ} : List (ElementaryGate n) → ℕ
  | [] => 0 | .cx _ _ _ :: gs => elemCountCX gs + 1 | _ :: gs => elemCountCX gs

/-- Number of Toffoli ($\mathrm{CCX}$) gates in a circuit. -/
def elemCountToffoli {n : ℕ} : List (ElementaryGate n) → ℕ
  | [] => 0 | .toffoli _ _ _ _ _ :: gs => elemCountToffoli gs + 1 | _ :: gs => elemCountToffoli gs

lemma elemCountH_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountH gs = (gs.filter fun g ↦ match g with | .h _ => true | _ => false).length := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [elemCountH, ih]

lemma elemCountZ_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountZ gs = (gs.filter fun g ↦ match g with | .z _ => true | _ => false).length := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [elemCountZ, ih]

lemma elemCountX_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountX gs = (gs.filter fun g ↦ match g with | .x _ => true | _ => false).length := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [elemCountX, ih]

lemma elemCountCX_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountCX gs =
      (gs.filter fun g ↦ match g with | .cx _ _ _ => true | _ => false).length := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [elemCountCX, ih]

lemma elemCountToffoli_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountToffoli gs =
      (gs.filter fun g ↦ match g with | .toffoli _ _ _ _ _ => true | _ => false).length := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [elemCountToffoli, ih]

@[simp] lemma elemCountH_nil (n : ℕ) : elemCountH ([] : List (ElementaryGate n)) = 0 := by rfl

@[simp] lemma elemCountH_cons_h {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountH (.h t :: gs) = elemCountH gs + 1 := by rfl

@[simp] lemma elemCountH_cons_z {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountH (.z t :: gs) = elemCountH gs := by rfl

@[simp] lemma elemCountH_cons_x {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountH (.x t :: gs) = elemCountH gs := by rfl

@[simp] lemma elemCountH_cons_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t)
    (gs : List (ElementaryGate n)) : elemCountH (.cx c t hc :: gs) = elemCountH gs := by rfl

@[simp] lemma elemCountH_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (ElementaryGate n)) :
    elemCountH (.toffoli c₁ c₂ t h₁ h₂ :: gs) = elemCountH gs := by rfl

@[simp] lemma elemCountH_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCountH (gs₁ ++ gs₂) = elemCountH gs₁ + elemCountH gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

@[simp] lemma elemCountZ_nil (n : ℕ) : elemCountZ ([] : List (ElementaryGate n)) = 0 := by rfl

@[simp] lemma elemCountZ_cons_h {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountZ (.h t :: gs) = elemCountZ gs := by rfl

@[simp] lemma elemCountZ_cons_z {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountZ (.z t :: gs) = elemCountZ gs + 1 := by rfl

@[simp] lemma elemCountZ_cons_x {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountZ (.x t :: gs) = elemCountZ gs := by rfl

@[simp] lemma elemCountZ_cons_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t)
    (gs : List (ElementaryGate n)) : elemCountZ (.cx c t hc :: gs) = elemCountZ gs := by rfl

@[simp] lemma elemCountZ_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (ElementaryGate n)) :
    elemCountZ (.toffoli c₁ c₂ t h₁ h₂ :: gs) = elemCountZ gs := by rfl

@[simp] lemma elemCountZ_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCountZ (gs₁ ++ gs₂) = elemCountZ gs₁ + elemCountZ gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

@[simp] lemma elemCountX_nil (n : ℕ) : elemCountX ([] : List (ElementaryGate n)) = 0 := by rfl

@[simp] lemma elemCountX_cons_h {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountX (.h t :: gs) = elemCountX gs := by rfl

@[simp] lemma elemCountX_cons_z {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountX (.z t :: gs) = elemCountX gs := by rfl

@[simp] lemma elemCountX_cons_x {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountX (.x t :: gs) = elemCountX gs + 1 := by rfl

@[simp] lemma elemCountX_cons_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t)
    (gs : List (ElementaryGate n)) : elemCountX (.cx c t hc :: gs) = elemCountX gs := by rfl

@[simp] lemma elemCountX_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (ElementaryGate n)) :
    elemCountX (.toffoli c₁ c₂ t h₁ h₂ :: gs) = elemCountX gs := by rfl

@[simp] lemma elemCountX_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCountX (gs₁ ++ gs₂) = elemCountX gs₁ + elemCountX gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

@[simp] lemma elemCountCX_nil (n : ℕ) : elemCountCX ([] : List (ElementaryGate n)) = 0 := by rfl

@[simp] lemma elemCountCX_cons_h {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountCX (.h t :: gs) = elemCountCX gs := by rfl

@[simp] lemma elemCountCX_cons_z {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountCX (.z t :: gs) = elemCountCX gs := by rfl

@[simp] lemma elemCountCX_cons_x {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountCX (.x t :: gs) = elemCountCX gs := by rfl

@[simp] lemma elemCountCX_cons_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t)
    (gs : List (ElementaryGate n)) :
    elemCountCX (.cx c t hc :: gs) = elemCountCX gs + 1 := by rfl

@[simp] lemma elemCountCX_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (gs : List (ElementaryGate n)) :
    elemCountCX (.toffoli c₁ c₂ t h₁ h₂ :: gs) = elemCountCX gs := by rfl

@[simp] lemma elemCountCX_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCountCX (gs₁ ++ gs₂) = elemCountCX gs₁ + elemCountCX gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

@[simp] lemma elemCountToffoli_nil (n : ℕ) :
    elemCountToffoli ([] : List (ElementaryGate n)) = 0 := by rfl

@[simp] lemma elemCountToffoli_cons_h {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountToffoli (.h t :: gs) = elemCountToffoli gs := by rfl

@[simp] lemma elemCountToffoli_cons_z {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountToffoli (.z t :: gs) = elemCountToffoli gs := by rfl

@[simp] lemma elemCountToffoli_cons_x {n : ℕ} (t : Fin n) (gs : List (ElementaryGate n)) :
    elemCountToffoli (.x t :: gs) = elemCountToffoli gs := by rfl

@[simp] lemma elemCountToffoli_cons_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t)
    (gs : List (ElementaryGate n)) :
    elemCountToffoli (.cx c t hc :: gs) = elemCountToffoli gs := by rfl

@[simp] lemma elemCountToffoli_cons_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (gs : List (ElementaryGate n)) :
    elemCountToffoli (.toffoli c₁ c₂ t h₁ h₂ :: gs) = elemCountToffoli gs + 1 := by rfl

@[simp] lemma elemCountToffoli_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCountToffoli (gs₁ ++ gs₂) = elemCountToffoli gs₁ + elemCountToffoli gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [ih]; omega

@[simp] lemma elemCountH_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountH gs.reverse = elemCountH gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountZ_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountZ gs.reverse = elemCountZ gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountX_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountX gs.reverse = elemCountX gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountCX_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountCX gs.reverse = elemCountCX gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountToffoli_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountToffoli gs.reverse = elemCountToffoli gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [ih]

/-- Sum of all five gate-type counts equals total circuit length. -/
lemma elemCount_sum_eq_length {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCountH gs + elemCountZ gs + elemCountX gs + elemCountCX gs +
      elemCountToffoli gs = gs.length := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp <;> omega

private def stepLayer {n : ℕ} (L : Fin n → ℕ) (g : ElementaryGate n) (q : Fin n) : ℕ :=
  if q ∈ elemGateSupport g then 1 + (elemGateSupport g).sup L else L q

/-- Greedy parallel layer depth of a gate list via qubit-wise `lastLayer` scheduling. -/
def elemCircuitDepth {n : ℕ} (gs : List (ElementaryGate n)) : ℕ :=
  Finset.univ.sup (gs.foldl stepLayer fun _ ↦ 0)

lemma elemCircuitDepth_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitDepth gs = Finset.univ.sup
      (gs.foldl (fun L g q ↦ if q ∈ elemGateSupport g then 1 + (elemGateSupport g).sup L
        else L q) fun _ ↦ 0) := by rfl

@[simp] lemma elemCircuitDepth_nil (n : ℕ) :
    elemCircuitDepth ([] : List (ElementaryGate n)) = 0 := by simp [elemCircuitDepth]

private lemma foldl_stepLayer_le_length {n : ℕ} (gs : List (ElementaryGate n)) (L : Fin n → ℕ) :
    Finset.univ.sup (gs.foldl stepLayer L) ≤ Finset.univ.sup L + gs.length := by
  induction gs generalizing L with
  | nil => simp
  | cons g gs ih =>
    have hstep : Finset.univ.sup (stepLayer L g) ≤ Finset.univ.sup L + 1 :=
      Finset.sup_le fun q _ ↦ by
        dsimp [stepLayer]; split_ifs
        · have := Finset.sup_mono (f := L) (Finset.subset_univ (elemGateSupport g)); omega
        · have := Finset.le_sup (f := L) (Finset.mem_univ q); omega
    simpa [List.foldl_cons, List.length_cons] using (ih (stepLayer L g)).trans (by omega)

/-- Parallel depth of any circuit is at most its gate count. -/
theorem elemCircuitDepth_le_length {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitDepth gs ≤ gs.length := by
  have h := foldl_stepLayer_le_length gs (fun _ ↦ 0)
  have h0 : (Finset.univ.sup fun _ : Fin n ↦ 0) = 0 := by simp
  rwa [h0, zero_add] at h

private lemma foldl_stepLayer_le_add {n : ℕ} (gs : List (ElementaryGate n))
    {L₁ L₂ : Fin n → ℕ} {c : ℕ} (h : ∀ q, L₁ q ≤ L₂ q + c) (q : Fin n) :
    gs.foldl stepLayer L₁ q ≤ gs.foldl stepLayer L₂ q + c := by
  induction gs generalizing L₁ L₂ with
  | nil => exact h q
  | cons g gs ih =>
    refine ih fun x ↦ ?_
    dsimp [stepLayer]; split_ifs
    · have hsup : (elemGateSupport g).sup L₁ ≤ (elemGateSupport g).sup L₂ + c :=
        Finset.sup_le fun y hy ↦ (h y).trans (Nat.add_le_add_right (Finset.le_sup hy) c)
      omega
    · exact h x

/-- Parallel depth is subadditive under circuit concatenation. -/
theorem elemCircuitDepth_append_le {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCircuitDepth (gs₁ ++ gs₂) ≤ elemCircuitDepth gs₁ + elemCircuitDepth gs₂ := by
  dsimp [elemCircuitDepth]; rw [List.foldl_append]
  refine Finset.sup_le fun q _ ↦ ?_
  have h0 : ∀ x, gs₁.foldl stepLayer (fun _ ↦ 0) x ≤
      (0 : ℕ) + Finset.univ.sup (gs₁.foldl stepLayer fun _ ↦ 0) :=
    fun x ↦ by simpa using Finset.le_sup (f := gs₁.foldl stepLayer fun _ ↦ 0) (Finset.mem_univ x)
  have h1 := foldl_stepLayer_le_add gs₂ h0 q
  have h2 := Finset.le_sup (f := gs₂.foldl stepLayer fun _ ↦ 0) (Finset.mem_univ q)
  omega

private lemma le_foldl_stepLayer {n : ℕ} (gs : List (ElementaryGate n)) (L : Fin n → ℕ)
    (q : Fin n) : L q ≤ gs.foldl stepLayer L q := by
  induction gs generalizing L with
  | nil => exact le_rfl
  | cons g gs ih =>
    refine le_trans ?_ (ih (stepLayer L g))
    dsimp [stepLayer]; split_ifs with hq
    · have := Finset.le_sup (f := L) hq; omega
    · exact le_rfl

private lemma foldl_stepLayer_le_one_of_disjoint {n : ℕ} (gs : List (ElementaryGate n))
    (L : Fin n → ℕ) (hL : ∀ q, L q ≤ 1) (hzero : ∀ g ∈ gs, ∀ q ∈ elemGateSupport g, L q = 0)
    (hpw : gs.Pairwise fun a b ↦ Disjoint (elemGateSupport a) (elemGateSupport b)) :
    ∀ q, gs.foldl stepLayer L q ≤ 1 := by
  induction gs generalizing L with
  | nil => exact hL
  | cons g gs ih =>
    rw [List.pairwise_cons] at hpw
    refine ih (stepLayer L g) (fun q ↦ ?_) (fun g' hg' q hq ↦ ?_) hpw.2
    · dsimp [stepLayer]; split_ifs
      · have hsup : (elemGateSupport g).sup L ≤ 0 :=
          Finset.sup_le fun y hy ↦ (hzero g List.mem_cons_self y hy).le
        omega
      · exact hL q
    · have hnot : q ∉ elemGateSupport g := Finset.disjoint_right.mp (hpw.1 g' hg') hq
      simp only [stepLayer, hnot, ↓reduceIte]
      exact hzero g' (List.mem_cons_of_mem g hg') q hq

/-- A list of gates with pairwise disjoint qubit supports has parallel depth at most $1$. -/
theorem elemCircuitDepth_le_one_of_pairwise_disjoint {n : ℕ} (gs : List (ElementaryGate n))
    (hpw : gs.Pairwise fun a b ↦ Disjoint (elemGateSupport a) (elemGateSupport b)) :
    elemCircuitDepth gs ≤ 1 :=
  Finset.sup_le fun q _ ↦ foldl_stepLayer_le_one_of_disjoint gs (fun _ ↦ 0)
    (fun _ ↦ Nat.zero_le _) (fun _ _ _ _ ↦ rfl) hpw q

/-- A nonempty list of gates with pairwise disjoint qubit supports has parallel depth $1$. -/
theorem elemCircuitDepth_eq_one_of_pairwise_disjoint {n : ℕ} {gs : List (ElementaryGate n)}
    (hgs : gs ≠ [])
    (hpw : gs.Pairwise fun a b ↦ Disjoint (elemGateSupport a) (elemGateSupport b)) :
    elemCircuitDepth gs = 1 := by
  have hle := elemCircuitDepth_le_one_of_pairwise_disjoint gs hpw
  cases gs with
  | nil => exact absurd rfl hgs
  | cons g gs =>
    obtain ⟨q, hq⟩ := elemGateSupport_nonempty g
    have h1 : 1 ≤ elemCircuitDepth (g :: gs) := by
      have hs : 1 ≤ stepLayer (fun _ ↦ 0) g q := by simp [stepLayer, hq]
      exact hs.trans ((le_foldl_stepLayer gs _ q).trans
        (Finset.le_sup (f := (g :: gs).foldl stepLayer fun _ ↦ 0) (Finset.mem_univ q)))
    omega

/-- Predicate identifying classical reversible elementary gates (`X`, `CX`, `CCX`). -/
def elemGateIsClassical {n : ℕ} : ElementaryGate n → Prop
  | .h _ => False | .z _ => False | _ => True

lemma elemGateIsClassical_def {n : ℕ} (g : ElementaryGate n) :
    elemGateIsClassical g ↔ match g with | .h _ => False | .z _ => False | _ => True := by
  cases g <;> simp [elemGateIsClassical]

@[simp, grind =] lemma elemGateIsClassical_h {n : ℕ} (t : Fin n) :
    elemGateIsClassical (ElementaryGate.h t) ↔ False := by simp [elemGateIsClassical]

@[simp, grind =] lemma elemGateIsClassical_z {n : ℕ} (t : Fin n) :
    elemGateIsClassical (ElementaryGate.z t) ↔ False := by simp [elemGateIsClassical]

@[simp, grind =] lemma elemGateIsClassical_x {n : ℕ} (t : Fin n) :
    elemGateIsClassical (ElementaryGate.x t) ↔ True := by simp [elemGateIsClassical]

@[simp, grind =] lemma elemGateIsClassical_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t) :
    elemGateIsClassical (ElementaryGate.cx c t hc) ↔ True := by simp [elemGateIsClassical]

@[simp, grind =] lemma elemGateIsClassical_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    elemGateIsClassical (ElementaryGate.toffoli c₁ c₂ t h₁ h₂) ↔ True := by
  simp [elemGateIsClassical]

/-- Predicate asserting that every gate in a circuit is classical (`X`, `CX`, or `CCX`). -/
def elemCircuitIsClassical {n : ℕ} (gs : List (ElementaryGate n)) : Prop :=
  ∀ g ∈ gs, elemGateIsClassical g

lemma elemCircuitIsClassical_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitIsClassical gs ↔ ∀ g ∈ gs, elemGateIsClassical g := Iff.rfl

@[simp] lemma elemCircuitIsClassical_nil (n : ℕ) :
    elemCircuitIsClassical ([] : List (ElementaryGate n)) := fun _ h ↦ by simp at h

@[simp] lemma elemCircuitIsClassical_cons {n : ℕ} (g : ElementaryGate n)
    (gs : List (ElementaryGate n)) :
    elemCircuitIsClassical (g :: gs) ↔ elemGateIsClassical g ∧ elemCircuitIsClassical gs := by
  simp [elemCircuitIsClassical]

@[simp] lemma elemCircuitIsClassical_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCircuitIsClassical (gs₁ ++ gs₂) ↔
      elemCircuitIsClassical gs₁ ∧ elemCircuitIsClassical gs₂ := by
  simp [elemCircuitIsClassical, or_imp, forall_and]

@[simp] lemma elemCircuitIsClassical_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitIsClassical gs.reverse ↔ elemCircuitIsClassical gs := by
  simp [elemCircuitIsClassical]

lemma elemCircuitIsClassical_iff_countH_countZ {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitIsClassical gs ↔ elemCountH gs = 0 ∧ elemCountZ gs = 0 := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [ih]

/-- Classical bitstring permutation induced by an `ElementaryGate n`. -/
def elemGateEquiv {n : ℕ} : ElementaryGate n → Equiv.Perm (Fin n → Bool)
  | .h _ | .z _ => Equiv.refl _
  | .x t => bitFlipEquiv t
  | .cx c t hc => ctrlFlipEquiv (Finset.notMem_singleton.mpr hc.symm) (Finset.notMem_empty t)
  | .toffoli c₁ c₂ t h₁ h₂ =>
    ctrlFlipEquiv (pos := {c₁, c₂}) (neg := ∅)
      (by simp [Finset.mem_insert, Finset.mem_singleton, h₁.symm, h₂.symm]) (Finset.notMem_empty t)

lemma elemGateEquiv_def {n : ℕ} (g : ElementaryGate n) :
    elemGateEquiv g = match g with
      | .h _ | .z _ => Equiv.refl _ | .x t => bitFlipEquiv t
      | .cx c t hc => ctrlFlipEquiv (Finset.notMem_singleton.mpr hc.symm) (Finset.notMem_empty t)
      | .toffoli c₁ c₂ t h₁ h₂ =>
        ctrlFlipEquiv (pos := {c₁, c₂}) (neg := ∅)
          (by simp [Finset.mem_insert, Finset.mem_singleton, h₁.symm, h₂.symm])
          (Finset.notMem_empty t) := by cases g <;> rfl

@[simp, grind =] lemma elemGateEquiv_x {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    elemGateEquiv (ElementaryGate.x t) x = bitFlip t x := by simp [elemGateEquiv]

@[simp, grind =] lemma elemGateEquiv_cx {n : ℕ} (c t : Fin n) (hc : c ≠ t) (x : Fin n → Bool) :
    elemGateEquiv (ElementaryGate.cx c t hc) x = if x c then bitFlip t x else x := by
  simp [elemGateEquiv, ctrlCond_def]

@[simp, grind =] lemma elemGateEquiv_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (x : Fin n → Bool) :
    elemGateEquiv (ElementaryGate.toffoli c₁ c₂ t h₁ h₂) x =
      if x c₁ && x c₂ then bitFlip t x else x := by
  simp [elemGateEquiv, ctrlCond_def]

@[simp] lemma elemGateEquiv_symm {n : ℕ} (g : ElementaryGate n) :
    (elemGateEquiv g).symm = elemGateEquiv g := by
  cases g with
  | h _ | z _ => rfl
  | x _ => simp [elemGateEquiv]
  | cx _ _ _ => simp [elemGateEquiv, ctrlFlipEquiv_symm]
  | toffoli _ _ _ _ _ => simp [elemGateEquiv, ctrlFlipEquiv_symm]

lemma elemGateEquiv_apply_of_notMem {n : ℕ} {g : ElementaryGate n} {q : Fin n}
    (hq : q ∉ elemGateSupport g) (x : Fin n → Bool) : elemGateEquiv g x q = x q := by
  cases g with
  | h _ | z _ => rfl
  | x t => simp only [elemGateSupport_x, Finset.mem_singleton] at hq; simp [bitFlip_ne x hq]
  | cx c t hc =>
    simp only [elemGateSupport_cx, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp only [elemGateEquiv_cx]; split_ifs <;> simp [bitFlip_ne x hq.2]
  | toffoli c₁ c₂ t h₁ h₂ =>
    simp only [elemGateSupport_toffoli, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp only [elemGateEquiv_toffoli]; split_ifs <;> simp [bitFlip_ne x hq.2.2]

/-- Left-to-right classical permutation of a circuit on `Fin n → Bool`. -/
def elemCircuitEquiv {n : ℕ} : List (ElementaryGate n) → Equiv.Perm (Fin n → Bool)
  | [] => Equiv.refl _
  | g :: gs => (elemGateEquiv g).trans (elemCircuitEquiv gs)

lemma elemCircuitEquiv_def {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitEquiv gs = match gs with
      | [] => Equiv.refl _ | g :: gs => (elemGateEquiv g).trans (elemCircuitEquiv gs) := by
  cases gs <;> rfl

@[simp] lemma elemCircuitEquiv_nil (n : ℕ) :
    elemCircuitEquiv ([] : List (ElementaryGate n)) = Equiv.refl (Fin n → Bool) := by rfl

@[simp] lemma elemCircuitEquiv_cons {n : ℕ} (g : ElementaryGate n)
    (gs : List (ElementaryGate n)) :
    elemCircuitEquiv (g :: gs) = (elemGateEquiv g).trans (elemCircuitEquiv gs) := by rfl

@[simp] lemma elemCircuitEquiv_append {n : ℕ} (gs₁ gs₂ : List (ElementaryGate n)) :
    elemCircuitEquiv (gs₁ ++ gs₂) =
      (elemCircuitEquiv gs₁).trans (elemCircuitEquiv gs₂) := by
  induction gs₁ with | nil => ext x; simp | cons g gs₁ ih => simp [ih]; rfl

@[simp] lemma elemCircuitEquiv_reverse {n : ℕ} (gs : List (ElementaryGate n)) :
    elemCircuitEquiv gs.reverse = (elemCircuitEquiv gs).symm := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, elemCircuitEquiv_append, elemCircuitEquiv_cons,
      elemCircuitEquiv_nil, Equiv.trans_refl, ih, Equiv.symm_trans]
    rw [elemGateEquiv_symm]

lemma elemCircuitEquiv_apply_of_notMem {n : ℕ} {gs : List (ElementaryGate n)} {q : Fin n}
    (hq : ∀ g ∈ gs, q ∉ elemGateSupport g) (x : Fin n → Bool) :
    elemCircuitEquiv gs x q = x q := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [elemCircuitEquiv_cons, Equiv.trans_apply]
    rw [ih (fun g' hg' ↦ hq g' (List.mem_cons_of_mem g hg'))]
    exact elemGateEquiv_apply_of_notMem (hq g List.mem_cons_self) x

lemma elemGateUnitary_ket_of_isClassical {n : ℕ} {g : ElementaryGate n}
    (hg : elemGateIsClassical g) (x : Fin n → Bool) :
    elemGateUnitary g (ket x) = ket (elemGateEquiv g x) := by
  cases g with
  | h _ | z _ => simp at hg
  | x _ => simp [pauliXOp_ket]
  | cx _ _ _ => simp [elemGateEquiv, cnotOp_def]
  | toffoli _ _ _ _ _ => simp [elemGateEquiv, toffoliOp_def]

/-- Action of a classical elementary circuit on a computational basis ket. -/
theorem elemCircuitUnitary_ket_of_isClassical {n : ℕ} {gs : List (ElementaryGate n)}
    (hgs : elemCircuitIsClassical gs) (x : Fin n → Bool) :
    elemCircuitUnitary gs (ket x) = ket (elemCircuitEquiv gs x) := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [elemCircuitIsClassical_cons] at hgs
    simp [elemGateUnitary_ket_of_isClassical hgs.1 x, ih hgs.2]

/-- Coordinate evaluation of a classical circuit unitary on an arbitrary quantum state. -/
theorem elemCircuitUnitary_apply_of_isClassical {n : ℕ} {gs : List (ElementaryGate n)}
    (hgs : elemCircuitIsClassical gs) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (elemCircuitUnitary gs ψ).ofLp x = ψ.ofLp ((elemCircuitEquiv gs).symm x) := by
  have hsum : ψ = ∑ y : Fin n → Bool, ψ.ofLp y • ket y := by ext z; simp [ket_apply]
  conv_lhs => rw [hsum]
  simp only [map_sum, map_smul, elemCircuitUnitary_ket_of_isClassical hgs,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((elemCircuitEquiv gs).symm x)]
  · simp
  · intro y _ hy
    have hne : x ≠ elemCircuitEquiv gs y := fun h ↦ hy ((Equiv.symm_apply_eq _).mpr h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end ElementaryGatesAndDepth

section RegisterEmbedding

/-- Embed an $m$-qubit elementary gate into $n$ qubits along `f : Fin m ↪ Fin n`. -/
def embedElemGate {m n : ℕ} (f : Fin m ↪ Fin n) : ElementaryGate m → ElementaryGate n
  | .h t => .h (f t)
  | .z t => .z (f t)
  | .x t => .x (f t)
  | .cx c t hc => .cx (f c) (f t) (f.injective.ne hc)
  | .toffoli c₁ c₂ t h₁ h₂ =>
    .toffoli (f c₁) (f c₂) (f t) (f.injective.ne h₁) (f.injective.ne h₂)

lemma embedElemGate_def {m n : ℕ} (f : Fin m ↪ Fin n) (g : ElementaryGate m) :
    embedElemGate f g = match g with
      | .h t => .h (f t) | .z t => .z (f t) | .x t => .x (f t)
      | .cx c t hc => .cx (f c) (f t) (f.injective.ne hc)
      | .toffoli c₁ c₂ t h₁ h₂ =>
        .toffoli (f c₁) (f c₂) (f t) (f.injective.ne h₁) (f.injective.ne h₂) := by
  cases g <;> rfl

@[simp, grind =] lemma embedElemGate_h {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin m) :
    embedElemGate f (ElementaryGate.h t) = ElementaryGate.h (f t) := by rfl

@[simp, grind =] lemma embedElemGate_z {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin m) :
    embedElemGate f (ElementaryGate.z t) = ElementaryGate.z (f t) := by rfl

@[simp, grind =] lemma embedElemGate_x {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin m) :
    embedElemGate f (ElementaryGate.x t) = ElementaryGate.x (f t) := by rfl

@[simp, grind =] lemma embedElemGate_cx {m n : ℕ} (f : Fin m ↪ Fin n) (c t : Fin m)
    (hc : c ≠ t) : embedElemGate f (ElementaryGate.cx c t hc) =
      ElementaryGate.cx (f c) (f t) (f.injective.ne hc) := by rfl

@[simp, grind =] lemma embedElemGate_toffoli {m n : ℕ} (f : Fin m ↪ Fin n) (c₁ c₂ t : Fin m)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    embedElemGate f (ElementaryGate.toffoli c₁ c₂ t h₁ h₂) =
      ElementaryGate.toffoli (f c₁) (f c₂) (f t)
        (f.injective.ne h₁) (f.injective.ne h₂) := by rfl

@[simp] lemma elemGateSupport_embedElemGate {m n : ℕ} (f : Fin m ↪ Fin n) (g : ElementaryGate m) :
    elemGateSupport (embedElemGate f g) = (elemGateSupport g).image f := by
  cases g <;> simp [Finset.image_insert]

@[simp] lemma elemGateIsClassical_embedElemGate {m n : ℕ} (f : Fin m ↪ Fin n)
    (g : ElementaryGate m) :
    elemGateIsClassical (embedElemGate f g) ↔ elemGateIsClassical g := by cases g <;> simp

/-- Embed an $m$-qubit circuit into $n$ qubits along `f : Fin m ↪ Fin n`. -/
def embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n) (gs : List (ElementaryGate m)) :
    List (ElementaryGate n) := gs.map (embedElemGate f)

lemma embedElemCircuit_def {m n : ℕ} (f : Fin m ↪ Fin n) (gs : List (ElementaryGate m)) :
    embedElemCircuit f gs = gs.map (embedElemGate f) := by rfl

@[simp] lemma embedElemCircuit_nil {m n : ℕ} (f : Fin m ↪ Fin n) :
    embedElemCircuit f [] = [] := by rfl

@[simp] lemma embedElemCircuit_cons {m n : ℕ} (f : Fin m ↪ Fin n) (g : ElementaryGate m)
    (gs : List (ElementaryGate m)) :
    embedElemCircuit f (g :: gs) = embedElemGate f g :: embedElemCircuit f gs := by rfl

@[simp] lemma embedElemCircuit_append {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs₁ gs₂ : List (ElementaryGate m)) :
    embedElemCircuit f (gs₁ ++ gs₂) =
      embedElemCircuit f gs₁ ++ embedElemCircuit f gs₂ := by simp [embedElemCircuit]

@[simp] lemma elemCountH_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) : elemCountH (embedElemCircuit f gs) = elemCountH gs := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountZ_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) : elemCountZ (embedElemCircuit f gs) = elemCountZ gs := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountX_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) : elemCountX (embedElemCircuit f gs) = elemCountX gs := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountCX_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) : elemCountCX (embedElemCircuit f gs) = elemCountCX gs := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [ih]

@[simp] lemma elemCountToffoli_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) :
    elemCountToffoli (embedElemCircuit f gs) = elemCountToffoli gs := by
  induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [ih]

private lemma foldl_stepLayer_embed {m n : ℕ} (f : Fin m ↪ Fin n) (gs : List (ElementaryGate m))
    (Lm : Fin m → ℕ) (Ln : Fin n → ℕ)
    (h1 : ∀ i, Ln (f i) = Lm i) (h2 : ∀ j, j ∉ Set.range f → Ln j = 0) :
    (∀ i, (embedElemCircuit f gs).foldl stepLayer Ln (f i) = gs.foldl stepLayer Lm i) ∧
      (∀ j, j ∉ Set.range f → (embedElemCircuit f gs).foldl stepLayer Ln j = 0) := by
  induction gs generalizing Lm Ln with
  | nil => exact ⟨h1, h2⟩
  | cons g gs ih =>
    refine ih (stepLayer Lm g) (stepLayer Ln (embedElemGate f g)) (fun i ↦ ?_) (fun j hj ↦ ?_)
    · dsimp [stepLayer]
      have hsup : (Finset.image (⇑f) (elemGateSupport g)).sup Ln = (elemGateSupport g).sup Lm := by
        rw [Finset.sup_image]; exact Finset.sup_congr rfl fun k _ ↦ h1 k
      simp only [elemGateSupport_embedElemGate, Finset.mem_image, f.injective.eq_iff,
        exists_eq_right, h1 i]
      split_ifs
      · rw [hsup]
      · rfl
    · have hnot : j ∉ elemGateSupport (embedElemGate f g) := by
        rw [elemGateSupport_embedElemGate, Finset.mem_image]
        rintro ⟨i, _, rfl⟩; exact hj ⟨i, rfl⟩
      simp only [stepLayer, hnot, ↓reduceIte]; exact h2 j hj

/-- Register embedding preserves greedy parallel circuit depth identically. -/
theorem elemCircuitDepth_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) :
    elemCircuitDepth (embedElemCircuit f gs) = elemCircuitDepth gs := by
  obtain ⟨h1, h2⟩ := foldl_stepLayer_embed f gs (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  dsimp [elemCircuitDepth]; refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj; rw [h1 i]; exact Finset.le_sup (Finset.mem_univ i)
    · rw [h2 j hj]; exact Nat.zero_le _
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [← h1 i]; exact Finset.le_sup (Finset.mem_univ (f i))

theorem elemCircuitDepth_embedElemCircuit_le {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) :
    elemCircuitDepth (embedElemCircuit f gs) ≤ elemCircuitDepth gs :=
  (elemCircuitDepth_embedElemCircuit f gs).le

@[simp] lemma elemCircuitIsClassical_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) :
    elemCircuitIsClassical (embedElemCircuit f gs) ↔ elemCircuitIsClassical gs := by
  simp [elemCircuitIsClassical, embedElemCircuit]

private lemma extend_comp {m n : ℕ} (f : Fin m ↪ Fin n) (u : Fin m → Bool) (x : Fin n → Bool) :
    Function.extend f u x ∘ f = u := funext fun i ↦ f.injective.extend_apply u x i

private lemma extend_comp_self {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin n → Bool) :
    Function.extend f (x ∘ f) x = x := by
  ext j; by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj; exact f.injective.extend_apply (x ∘ f) x i
  · exact Function.extend_apply' (x ∘ f) x j hj

private lemma extend_update {m n : ℕ} (f : Fin m ↪ Fin n) (u : Fin m → Bool) (x : Fin n → Bool)
    (t : Fin m) (b : Bool) :
    Function.extend f (Function.update u t b) x =
      Function.update (Function.extend f u x) (f t) b := by
  ext j; by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    simp [f.injective.extend_apply, Function.update_apply, f.injective.eq_iff]
  · have hne : j ≠ f t := fun h ↦ hj ⟨t, h.symm⟩
    simp [Function.extend_apply' _ _ j hj, Function.update_of_ne hne]

private lemma extend_bitFlip {m n : ℕ} (f : Fin m ↪ Fin n) (u : Fin m → Bool) (x : Fin n → Bool)
    (t : Fin m) : Function.extend f (bitFlip t u) x = bitFlip (f t) (Function.extend f u x) := by
  rw [bitFlip_apply, bitFlip_apply, extend_update, f.injective.extend_apply u x t]

lemma elemGateEquiv_embedElemGate {m n : ℕ} (f : Fin m ↪ Fin n) (g : ElementaryGate m)
    (x : Fin n → Bool) :
    elemGateEquiv (embedElemGate f g) x = Function.extend f (elemGateEquiv g (x ∘ f)) x := by
  cases g with
  | h _ | z _ => simp [elemGateEquiv, extend_comp_self]
  | x t => simp [extend_bitFlip, extend_comp_self]
  | cx c t _ =>
    simp only [embedElemGate_cx, elemGateEquiv_cx, Function.comp_apply]
    split_ifs
    · rw [extend_bitFlip, extend_comp_self]
    · exact (extend_comp_self f x).symm
  | toffoli c₁ c₂ t _ _ =>
    simp only [embedElemGate_toffoli, elemGateEquiv_toffoli, Function.comp_apply]
    split_ifs
    · rw [extend_bitFlip, extend_comp_self]
    · exact (extend_comp_self f x).symm

/-- Classical permutation semantics of `embedElemCircuit f gs`. -/
theorem elemCircuitEquiv_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) (x : Fin n → Bool) :
    elemCircuitEquiv (embedElemCircuit f gs) x =
      Function.extend f (elemCircuitEquiv gs (x ∘ f)) x := by
  induction gs generalizing x with
  | nil => simp [extend_comp_self]
  | cons g gs ih =>
    simp only [embedElemCircuit_cons, elemCircuitEquiv_cons, Equiv.trans_apply,
      elemGateEquiv_embedElemGate, ih, extend_comp]
    ext j; by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj; rw [f.injective.extend_apply, f.injective.extend_apply]
    · simp only [Function.extend_apply' _ _ j hj]

/-- Action of an embedded classical circuit on computational basis kets. -/
theorem embedElemCircuit_ket_of_isClassical {m n : ℕ} (f : Fin m ↪ Fin n)
    {gs : List (ElementaryGate m)} (hgs : elemCircuitIsClassical gs) (x : Fin n → Bool) :
    elemCircuitUnitary (embedElemCircuit f gs) (ket x) =
      ket (Function.extend f (elemCircuitEquiv gs (x ∘ f)) x) := by
  have hc := (elemCircuitIsClassical_embedElemCircuit f gs).mpr hgs
  rw [elemCircuitUnitary_ket_of_isClassical hc, elemCircuitEquiv_embedElemCircuit]

/-- Restrict an $n$-qubit state along `f : Fin m ↪ Fin n` to the $m$-qubit slice matching
spectator configuration `x` outside the range of `f`. -/
noncomputable def restrictSlice {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin n → Bool) :
    QubitSpace n →ₗ[ℂ] QubitSpace m where
  toFun ψ := WithLp.toLp 2 fun u ↦ ψ.ofLp (Function.extend f u x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictSlice_def {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin n → Bool) (ψ : QubitSpace n) :
    restrictSlice f x ψ = WithLp.toLp 2 fun u ↦ ψ.ofLp (Function.extend f u x) := by rfl

@[simp, grind =] lemma restrictSlice_apply {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin n → Bool)
    (ψ : QubitSpace n) (u : Fin m → Bool) :
    (restrictSlice f x ψ).ofLp u = ψ.ofLp (Function.extend f u x) := by rfl

private lemma restrictSlice_elemGateUnitary {m n : ℕ} (f : Fin m ↪ Fin n) (x : Fin n → Bool)
    (g : ElementaryGate m) (ψ : QubitSpace n) :
    restrictSlice f x (elemGateUnitary (embedElemGate f g) ψ) =
      elemGateUnitary g (restrictSlice f x ψ) := by
  ext u; cases g with
  | h _ => simp only [embedElemGate_h, elemGateUnitary_h, restrictSlice_apply, hadamardOp_apply,
      f.injective.extend_apply, ← extend_update]
  | z _ => simp only [embedElemGate_z, elemGateUnitary_z, restrictSlice_apply,
      pauliZLinearIsometryEquiv_apply, pauliZOp_apply, f.injective.extend_apply]
  | x _ => simp only [embedElemGate_x, elemGateUnitary_x, restrictSlice_apply,
      pauliXLinearIsometryEquiv_apply, pauliXOp_apply, ← extend_bitFlip]
  | cx c _ _ =>
    simp only [embedElemGate_cx, elemGateUnitary_cx, restrictSlice_apply, cnotOp_def,
      multiControlledX_apply, ctrlFlipEquiv_apply]
    have hcond : ctrlCond ({f c} : Finset (Fin n)) ∅ (Function.extend f u x) =
        ctrlCond ({c} : Finset (Fin m)) ∅ u := by simp [ctrlCond_def, f.injective.extend_apply]
    rw [hcond]; split_ifs <;> simp [extend_bitFlip]
  | toffoli c₁ c₂ _ _ _ =>
    simp only [embedElemGate_toffoli, elemGateUnitary_toffoli, restrictSlice_apply, toffoliOp_def,
      multiControlledX_apply, ctrlFlipEquiv_apply]
    have hcond : ctrlCond ({f c₁, f c₂} : Finset (Fin n)) ∅ (Function.extend f u x) =
        ctrlCond ({c₁, c₂} : Finset (Fin m)) ∅ u := by
      simp [ctrlCond_def, f.injective.extend_apply]
    rw [hcond]; split_ifs <;> simp [extend_bitFlip]

/-- General Hilbert-space coordinate semantics of an embedded circuit via `restrictSlice`. -/
theorem elemCircuitUnitary_embedElemCircuit {m n : ℕ} (f : Fin m ↪ Fin n)
    (gs : List (ElementaryGate m)) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (elemCircuitUnitary (embedElemCircuit f gs) ψ).ofLp x =
      (elemCircuitUnitary gs (restrictSlice f x ψ)).ofLp (x ∘ f) := by
  have hrec : ∀ (l : List (ElementaryGate m)) (φ : QubitSpace n),
      restrictSlice f x (elemCircuitUnitary (embedElemCircuit f l) φ) =
        elemCircuitUnitary l (restrictSlice f x φ) := fun l ↦ by
    induction l with
    | nil => intro φ; ext u; simp
    | cons g gs ih =>
      intro φ; simp only [embedElemCircuit_cons, elemCircuitUnitary_cons,
        LinearIsometryEquiv.trans_apply, ih, restrictSlice_elemGateUnitary]
  simpa [restrictSlice_apply, extend_comp_self] using
    congrArg (fun φ : QubitSpace m ↦ φ.ofLp (x ∘ f)) (hrec gs ψ)

theorem elemCircuitUnitary_embedElemCircuit_congr {m n : ℕ} (f : Fin m ↪ Fin n)
    {gs₁ gs₂ : List (ElementaryGate m)} (h : elemCircuitUnitary gs₁ = elemCircuitUnitary gs₂) :
    elemCircuitUnitary (embedElemCircuit f gs₁) =
      elemCircuitUnitary (embedElemCircuit f gs₂) := by
  ext ψ x; rw [elemCircuitUnitary_embedElemCircuit, elemCircuitUnitary_embedElemCircuit, h]

theorem elemCircuitUnitary_embedElemCircuit_multiControlledX {m n : ℕ} (f : Fin m ↪ Fin n)
    {gs : List (ElementaryGate m)} {pos : Finset (Fin m)} {t : Fin m} (hp : t ∉ pos)
    (h : elemCircuitUnitary gs =
      multiControlledX (pos := pos) (neg := ∅) hp (Finset.notMem_empty t)) :
    elemCircuitUnitary (embedElemCircuit f gs) =
      multiControlledX (pos := pos.image f) (neg := ∅)
        (fun hm ↦ hp (by rcases Finset.mem_image.mp hm with ⟨c, hc, he⟩; rwa [← f.injective he]))
        (Finset.notMem_empty (f t)) := by
  ext ψ x
  rw [elemCircuitUnitary_embedElemCircuit, h, multiControlledX_apply, multiControlledX_apply,
    restrictSlice_apply, ctrlFlipEquiv_apply, ctrlFlipEquiv_apply]
  have hcond : ctrlCond (pos.image f) ∅ x = ctrlCond pos ∅ (x ∘ f) := by simp [ctrlCond_def]
  rw [hcond]; refine congrArg ψ.ofLp ?_
  split_ifs
  · rw [extend_bitFlip, extend_comp_self]
  · exact extend_comp_self f x

end RegisterEmbedding

section Witnesses

/-- Concrete 4-qubit witness separating depth-$1$ parallel and depth-$2$ sequential circuits. -/
theorem elemCircuitDepth_fin_four_witness :
    elemCircuitDepth ([.cx (0 : Fin 4) 1 (by decide), .cx 2 3 (by decide)]) = 1 ∧
      elemCircuitDepth ([.cx (0 : Fin 4) 1 (by decide), .cx 1 2 (by decide)]) = 2 := by
  refine ⟨elemCircuitDepth_eq_one_of_pairwise_disjoint (by simp) (by simp), by decide⟩

end Witnesses

end QuantumInformation
