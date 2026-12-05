module

public import PaperLib.Algebra.Bialgebra.SkewPairing
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal

/-!
# Quasitriangular Bialgebras, Universal $R$-Matrices, and Braided Module Categories

Quasitriangular and triangular bialgebras, universal $R$-matrices, counit normalizations, the
quantum Yang--Baxter equation, opposite quasitriangular structures, Sweedler's four-dimensional
triangular Hopf realization, antipode identities, and braided and symmetric monoidal categories of
modules over a quasitriangular bialgebra.

## Main declarations

- `PaperLib.Bialgebra.leg12`, `PaperLib.Bialgebra.leg23`, `PaperLib.Bialgebra.leg13`,
  `PaperLib.Bialgebra.IsQuasitriangular`, `PaperLib.Bialgebra.IsTriangular`,
  `PaperLib.Bialgebra.monodromyUnit`, `PaperLib.Bialgebra.quasitriangularOp`,
  `PaperLib.Bialgebra.IsQuasitriangular.yang_baxter`,
  `PaperLib.HopfAlgebra.SweedlerFour.rMatrixUnit`, `PaperLib.HopfAlgebra.map_antipode_id_rMatrix`,
  `PaperLib.BialgebraModule.quasitriangularBraiding`,
  `PaperLib.HopfModuleCat.braidedCategoryOfQuasitriangular`,
  `PaperLib.FiniteHopfModuleCat.braidedCategoryOfQuasitriangular`.
-/

public section

open scoped TensorProduct
open CategoryTheory MonoidalCategory BraidedCategory

namespace PaperLib.Bialgebra
section Algebra
variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
/-- First-and-second leg $k$-algebra embedding $a \otimes b \mapsto a \otimes (b \otimes 1)$. -/
@[expose] noncomputable def leg12 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp Algebra.TensorProduct.includeLeft

/-- Definitional unfolding of `PaperLib.Bialgebra.leg12`. -/
theorem leg12_def : (leg12 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)) =
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp Algebra.TensorProduct.includeLeft := rfl

/-- Action of `PaperLib.Bialgebra.leg12` on a pure tensor $a \otimes b$. -/
@[simp, grind =] theorem leg12_tmul (a b : H) : leg12 (a ⊗ₜ[k] b) = a ⊗ₜ[k] (b ⊗ₜ[k] (1 : H)) := rfl

/-- Second-and-third leg $k$-algebra embedding $a \otimes b \mapsto 1 \otimes (a \otimes b)$. -/
@[expose] noncomputable def leg23 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.includeRight

/-- Definitional unfolding of `PaperLib.Bialgebra.leg23`. -/
theorem leg23_def :
    (leg23 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)) = Algebra.TensorProduct.includeRight := rfl

/-- Action of `PaperLib.Bialgebra.leg23` on a pure tensor $a \otimes b$. -/
@[simp, grind =] theorem leg23_tmul (a b : H) : leg23 (a ⊗ₜ[k] b) = (1 : H) ⊗ₜ[k] (a ⊗ₜ[k] b) := rfl

/-- First-and-third leg $k$-algebra embedding $a \otimes b \mapsto a \otimes (1 \otimes b)$. -/
@[expose] noncomputable def leg13 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  (Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp Algebra.TensorProduct.includeRight

/-- Definitional unfolding of `PaperLib.Bialgebra.leg13`. -/
theorem leg13_def : (leg13 : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H)) =
    (Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp Algebra.TensorProduct.includeRight := rfl

/-- Action of `PaperLib.Bialgebra.leg13` on a pure tensor $a \otimes b$. -/
@[simp, grind =] theorem leg13_tmul (a b : H) : leg13 (a ⊗ₜ[k] b) = a ⊗ₜ[k] ((1 : H) ⊗ₜ[k] b) := rfl

variable (k) in
/-- Monodromy unit $\mathcal{Q} = \tau_{H, H}(\mathcal{R}) \cdot \mathcal{R}$ of $\mathcal{R}$. -/
@[expose] noncomputable def monodromyUnit (R : (H ⊗[k] H)ˣ) : (H ⊗[k] H)ˣ :=
  Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom R * R

/-- Definitional unfolding of `PaperLib.Bialgebra.monodromyUnit`. -/
theorem monodromyUnit_def (R : (H ⊗[k] H)ˣ) :
    monodromyUnit k R = Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom R * R :=
  rfl

/-- Underlying tensor element of `PaperLib.Bialgebra.monodromyUnit k R`. -/
@[simp, grind =] theorem val_monodromyUnit (R : (H ⊗[k] H)ˣ) : (monodromyUnit k R : H ⊗[k] H) =
    Algebra.TensorProduct.comm k H H (R : H ⊗[k] H) * (R : H ⊗[k] H) := rfl

/-- Underlying tensor element of `(PaperLib.Bialgebra.monodromyUnit k R)⁻¹`. -/
@[simp, grind =] theorem val_inv_monodromyUnit (R : (H ⊗[k] H)ˣ) :
    (↑(monodromyUnit k R)⁻¹ : H ⊗[k] H) =
      (↑R⁻¹ : H ⊗[k] H) * Algebra.TensorProduct.comm k H H (↑R⁻¹ : H ⊗[k] H) := by
  rw [monodromyUnit_def, mul_inv_rev, Units.val_mul, ← map_inv, Units.coe_map]; rfl

variable (k) in
/-- Opposite universal $R$-matrix $\mathcal{R}^{\mathrm{op}} = \tau_{H, H}(\mathcal{R})^{-1}$. -/
@[expose] noncomputable def quasitriangularOp (R : (H ⊗[k] H)ˣ) : (H ⊗[k] H)ˣ :=
  (Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom R)⁻¹

/-- Definitional unfolding of `PaperLib.Bialgebra.quasitriangularOp`. -/
theorem quasitriangularOp_def (R : (H ⊗[k] H)ˣ) : quasitriangularOp k R =
    (Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom R)⁻¹ := rfl

/-- Underlying tensor element of `PaperLib.Bialgebra.quasitriangularOp k R`. -/
@[simp, grind =] theorem val_quasitriangularOp (R : (H ⊗[k] H)ˣ) :
    (quasitriangularOp k R : H ⊗[k] H) = Algebra.TensorProduct.comm k H H (↑R⁻¹ : H ⊗[k] H) := by
  rw [quasitriangularOp_def, ← map_inv, Units.coe_map]; rfl

/-- Underlying tensor element of `(PaperLib.Bialgebra.quasitriangularOp k R)⁻¹`. -/
@[simp, grind =] theorem val_inv_quasitriangularOp (R : (H ⊗[k] H)ˣ) :
    (↑(quasitriangularOp k R)⁻¹ : H ⊗[k] H) = Algebra.TensorProduct.comm k H H (R : H ⊗[k] H) := by
  rw [quasitriangularOp_def, inv_inv, Units.coe_map]; rfl

/-- Applying `quasitriangularOp` twice returns $\mathcal{R}$. -/
@[simp, grind =] theorem quasitriangularOp_quasitriangularOp (R : (H ⊗[k] H)ˣ) :
    quasitriangularOp k (quasitriangularOp k R) = R := by
  ext
  rw [val_quasitriangularOp, val_inv_quasitriangularOp]
  exact _root_.TensorProduct.comm_comm k H H _
end Algebra

section Quasitriangular
variable (k : Type*) {H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
/-- A quasitriangular structure on a $k$-bialgebra $H$ is a unit $\mathcal{R} \in
(H \otimes_k H)^\times$ obeying almost cocommutativity and both coproduct hexagons. -/
class IsQuasitriangular (R : (H ⊗[k] H)ˣ) : Prop where
  /-- Almost cocommutativity $\Delta^{\mathrm{op}}(x) \mathcal{R} = \mathcal{R} \Delta(x)$. -/
  comulOp_mul (x : H) : Coalgebra.comulOp (k := k) x * (R : H ⊗[k] H) =
    (R : H ⊗[k] H) * Coalgebra.comul x
  /-- Left hexagon $\alpha((\Delta \otimes \mathrm{id})(\mathcal{R})) =
  \mathcal{R}_{13} \mathcal{R}_{23}$. -/
  comul_rTensor : Algebra.TensorProduct.assoc k k k H H H
      ((Coalgebra.comul (R := k)).rTensor H (R : H ⊗[k] H)) =
    leg13 (R : H ⊗[k] H) * leg23 (R : H ⊗[k] H)
  /-- Right hexagon $(\mathrm{id} \otimes \Delta)(\mathcal{R}) =
  \mathcal{R}_{13} \mathcal{R}_{12}$. -/
  comul_lTensor : (Coalgebra.comul (R := k)).lTensor H (R : H ⊗[k] H) =
    leg13 (R : H ⊗[k] H) * leg12 (R : H ⊗[k] H)

/-- A triangular structure on $H$ is a quasitriangular structure $\mathcal{R}$ satisfying
$\tau_{H, H}(\mathcal{R}) \mathcal{R} = 1$. -/
class IsTriangular (R : (H ⊗[k] H)ˣ) : Prop extends IsQuasitriangular k R where
  /-- Triangularity $\tau_{H, H}(\mathcal{R}) \mathcal{R} = 1$. -/
  comm_mul_self : Algebra.TensorProduct.comm k H H (R : H ⊗[k] H) * (R : H ⊗[k] H) = 1
variable {k}
/-- Characterization of `PaperLib.Bialgebra.IsQuasitriangular k R` by its three defining
axioms. -/
theorem isQuasitriangular_iff (R : (H ⊗[k] H)ˣ) : IsQuasitriangular k R ↔
    (∀ x : H, Coalgebra.comulOp (k := k) x * (R : H ⊗[k] H) = (R : H ⊗[k] H) * Coalgebra.comul x) ∧
    Algebra.TensorProduct.assoc k k k H H H ((Coalgebra.comul (R := k)).rTensor H (R : H ⊗[k] H)) =
      leg13 (R : H ⊗[k] H) * leg23 (R : H ⊗[k] H) ∧
    (Coalgebra.comul (R := k)).lTensor H (R : H ⊗[k] H) =
      leg13 (R : H ⊗[k] H) * leg12 (R : H ⊗[k] H) :=
  ⟨fun h ↦ ⟨h.comulOp_mul, h.comul_rTensor, h.comul_lTensor⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `PaperLib.Bialgebra.IsTriangular k R` by quasitriangularity and
$\tau_{H, H}(\mathcal{R}) \mathcal{R} = 1$. -/
theorem isTriangular_iff (R : (H ⊗[k] H)ˣ) : IsTriangular k R ↔
    IsQuasitriangular k R ∧ Algebra.TensorProduct.comm k H H (R : H ⊗[k] H) * (R : H ⊗[k] H) = 1 :=
  ⟨fun h ↦ ⟨h.toIsQuasitriangular, h.comm_mul_self⟩,
    fun ⟨h1, h2⟩ ↦ @IsTriangular.mk _ _ _ _ _ R h1 h2⟩

/-- For a triangular structure $\mathcal{R}$, the monodromy unit $\mathcal{Q}$ is $1$. -/
@[simp, grind =] theorem monodromyUnit_eq_one_of_isTriangular (R : (H ⊗[k] H)ˣ) [IsTriangular k R] :
    monodromyUnit k R = 1 := Units.ext (IsTriangular.comm_mul_self (k := k) (R := R))

private lemma tp_eq {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [Module k A] [Module k B]
    [AddCommMonoid C] (f g : A ⊗[k] B → C) (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y) (h : ∀ a b, f (a ⊗ₜ[k] b) = g (a ⊗ₜ[k] b)) (z : A ⊗[k] B) :
    f z = g z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [hf, hg, hx, hy]
  | tmul a b => exact h a b

private lemma tp_eq₂ {A₁ B₁ A₂ B₂ C : Type*} [AddCommMonoid A₁] [AddCommMonoid B₁] [Module k A₁]
    [Module k B₁] [AddCommMonoid A₂] [AddCommMonoid B₂] [Module k A₂] [Module k B₂]
    [AddCommMonoid C] (f g : A₁ ⊗[k] B₁ → A₂ ⊗[k] B₂ → C)
    (hf₁ : ∀ x y v, f (x + y) v = f x v + f y v) (hg₁ : ∀ x y v, g (x + y) v = g x v + g y v)
    (hf₂ : ∀ a b x y, f (a ⊗ₜ[k] b) (x + y) = f (a ⊗ₜ[k] b) x + f (a ⊗ₜ[k] b) y)
    (hg₂ : ∀ a b x y, g (a ⊗ₜ[k] b) (x + y) = g (a ⊗ₜ[k] b) x + g (a ⊗ₜ[k] b) y)
    (h : ∀ a b c d, f (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) = g (a ⊗ₜ[k] b) (c ⊗ₜ[k] d))
    (u : A₁ ⊗[k] B₁) (v : A₂ ⊗[k] B₂) : f u v = g u v :=
  tp_eq (k := k) (f · v) (g · v) (fun _ _ ↦ hf₁ _ _ _) (fun _ _ ↦ hg₁ _ _ _)
    (fun a b ↦ tp_eq (k := k) (f (a ⊗ₜ b)) (g (a ⊗ₜ b)) (hf₂ a b) (hg₂ a b) (h a b) v) u

private noncomputable def counitMidHom : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] H :=
  Algebra.TensorProduct.map (AlgHom.id k H) ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)))

private lemma counitMidHom_tmul (a b c : H) : counitMidHom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
    a ⊗ₜ[k] (Coalgebra.counit (R := k) b • c) := rfl

private lemma counitMidHom_leg13 (z : H ⊗[k] H) : counitMidHom (leg13 z) = z :=
  tp_eq (k := k) (fun z ↦ counitMidHom (leg13 z)) id (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simp [counitMidHom_tmul]) z

private lemma map_inv_unit_eq {A B : Type*} [Monoid A] [Monoid B] (f : A →* B) {u : Aˣ} {v w : Bˣ}
    (h : f u = v * w) : f (↑u⁻¹ : A) = (↑w⁻¹ : B) * (↑v⁻¹ : B) := by
  have hinv := congrArg (fun x : Bˣ ↦ (↑x⁻¹ : B)) (Units.ext h : Units.map f u = v * w)
  rwa [mul_inv_rev, Units.val_mul, ← map_inv, Units.coe_map] at hinv

/-- Left counit normalization $\lambda_H((\varepsilon \otimes \mathrm{id}_H)(\mathcal{R})) = 1$. -/
theorem IsQuasitriangular.lid_counit_rTensor (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (R : H ⊗[k] H)) = 1 := by
  have hl := tp_eq (k := k)
    (fun z ↦ counitMidHom (Algebra.TensorProduct.assoc k k k H H H
      ((Coalgebra.comul (R := k)).rTensor H z))) id (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun a b ↦ (tp_eq (k := k)
      (fun w ↦ counitMidHom (Algebra.TensorProduct.assoc k k k H H H (w ⊗ₜ[k] b)))
      (fun w ↦ _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H w) ⊗ₜ[k] b)
      (fun _ _ ↦ by simp [TensorProduct.add_tmul]) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ ↦ by simp [counitMidHom_tmul, TensorProduct.smul_tmul]) (Coalgebra.comul a)).trans
      (by simp [Coalgebra.lTensor_counit_comul])) (R : H ⊗[k] H)
  have hr := tp_eq (k := k) (fun z ↦ counitMidHom (leg23 z))
    (fun z ↦ (1 : H) ⊗ₜ[k] _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H z))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ ↦ rfl) (R : H ⊗[k] H)
  have h := congrArg (counitMidHom (k := k) (H := H)) (comul_rTensor (k := k) (R := R))
  rw [hl, id_eq, map_mul, counitMidHom_leg13, hr] at h
  have h1 : (1 : H) ⊗ₜ[k]
      _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (R : H ⊗[k] H)) = 1 := by
    rw [← one_mul ((1 : H) ⊗ₜ[k] _), ← Units.inv_mul R, mul_assoc, ← h, Units.inv_mul]
  simpa [Algebra.TensorProduct.one_def] using congrArg
    (fun u : H ⊗[k] H ↦ _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H u)) h1

/-- Right counit normalization $\rho_H((\mathrm{id}_H \otimes \varepsilon)(\mathcal{R})) = 1$. -/
theorem IsQuasitriangular.rid_counit_lTensor (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H (R : H ⊗[k] H)) = 1 := by
  have hl := tp_eq (k := k) (fun z ↦ counitMidHom ((Coalgebra.comul (R := k)).lTensor H z)) id
    (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun a b ↦ (tp_eq (k := k) (fun w ↦ counitMidHom (a ⊗ₜ[k] w))
      (fun w ↦ a ⊗ₜ[k] _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H w))
      (fun _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ ↦ by simp [TensorProduct.tmul_add])
      (fun _ _ ↦ rfl) (Coalgebra.comul b)).trans
      (by simp [Coalgebra.rTensor_counit_comul])) (R : H ⊗[k] H)
  have hr := tp_eq (k := k) (fun z ↦ counitMidHom (leg12 z))
    (fun z ↦ _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H z) ⊗ₜ[k] (1 : H))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ ↦ by simp [counitMidHom_tmul, TensorProduct.smul_tmul]) (R : H ⊗[k] H)
  have h := congrArg (counitMidHom (k := k) (H := H)) (comul_lTensor (k := k) (R := R))
  rw [hl, id_eq, map_mul, counitMidHom_leg13, hr] at h
  have h1 : _root_.TensorProduct.rid k H
      ((Coalgebra.counit (R := k)).lTensor H (R : H ⊗[k] H)) ⊗ₜ[k] (1 : H) = 1 := by
    rw [← one_mul (_ ⊗ₜ[k] (1 : H)), ← Units.inv_mul R, mul_assoc, ← h, Units.inv_mul]
  simpa [Algebra.TensorProduct.one_def] using congrArg
    (fun u : H ⊗[k] H ↦ _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H u)) h1

private lemma map_comulAlgHom_id_apply (z : H ⊗[k] H) :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) z =
      (Coalgebra.comul (R := k)).rTensor H z :=
  tp_eq (k := k) _ _ (map_add _) (map_add _) (fun _ _ ↦ rfl) z

private lemma map_id_comulAlgHom_apply (z : H ⊗[k] H) :
    Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) z =
      (Coalgebra.comul (R := k)).lTensor H z :=
  tp_eq (k := k) _ _ (map_add _) (map_add _) (fun _ _ ↦ rfl) z

/-- Left coproduct hexagon for $\mathcal{R}^{-1}$. -/
theorem IsQuasitriangular.comul_rTensor_inv (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    Algebra.TensorProduct.assoc k k k H H H
      ((Coalgebra.comul (R := k)).rTensor H (↑R⁻¹ : H ⊗[k] H)) =
    leg23 (↑R⁻¹ : H ⊗[k] H) * leg13 (↑R⁻¹ : H ⊗[k] H) := by
  have h := map_inv_unit_eq ((Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H))).toMonoidHom
    (u := R) (v := Units.map leg13.toMonoidHom R) (w := Units.map leg23.toMonoidHom R)
    ((congrArg _ (map_comulAlgHom_id_apply _)).trans (comul_rTensor (k := k) (R := R)))
  rw [← map_inv, ← map_inv, Units.coe_map, Units.coe_map] at h
  exact (congrArg _ (map_comulAlgHom_id_apply _)).symm.trans h

/-- Right coproduct hexagon for $\mathcal{R}^{-1}$. -/
theorem IsQuasitriangular.comul_lTensor_inv (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    (Coalgebra.comul (R := k)).lTensor H (↑R⁻¹ : H ⊗[k] H) =
      leg12 (↑R⁻¹ : H ⊗[k] H) * leg13 (↑R⁻¹ : H ⊗[k] H) := by
  have h := map_inv_unit_eq
    (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)).toMonoidHom
    (u := R) (v := Units.map leg13.toMonoidHom R) (w := Units.map leg12.toMonoidHom R)
    ((map_id_comulAlgHom_apply _).trans (comul_lTensor (k := k) (R := R)))
  rw [← map_inv, ← map_inv, Units.coe_map, Units.coe_map] at h
  exact (map_id_comulAlgHom_apply _).symm.trans h

/-- Left counit normalization $\lambda_H((\varepsilon \otimes \mathrm{id}_H)(\mathcal{R}^{-1})) =
1$. -/
theorem IsQuasitriangular.lid_counit_rTensor_inv (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H (↑R⁻¹ : H ⊗[k] H)) = 1 := by
  let f := (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))
  have hf := tp_eq (k := k) f
    (fun z ↦ _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H z))
    (map_add f) (fun _ _ ↦ by simp) fun _ _ ↦ rfl
  have h := map_inv_unit_eq f.toMonoidHom (u := R) (v := 1) (w := 1)
    ((hf _).trans ((lid_counit_rTensor R).trans (mul_one 1).symm))
  exact (hf (↑R⁻¹ : H ⊗[k] H)).symm.trans (by simpa using h)

/-- Right counit normalization $\rho_H((\mathrm{id}_H \otimes \varepsilon)(\mathcal{R}^{-1})) =
1$. -/
theorem IsQuasitriangular.rid_counit_lTensor_inv (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H (↑R⁻¹ : H ⊗[k] H)) = 1 := by
  let f := (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H))
  have hf := tp_eq (k := k) f
    (fun z ↦ _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H z))
    (map_add f) (fun _ _ ↦ by simp) fun _ _ ↦ rfl
  have h := map_inv_unit_eq f.toMonoidHom (u := R) (v := 1) (w := 1)
    ((hf _).trans ((rid_counit_lTensor R).trans (mul_one 1).symm))
  exact (hf (↑R⁻¹ : H ⊗[k] H)).symm.trans (by simpa using h)

/-- The quantum Yang--Baxter equation $\mathcal{R}_{12} \mathcal{R}_{13} \mathcal{R}_{23} =
\mathcal{R}_{23} \mathcal{R}_{13} \mathcal{R}_{12}$ in $H \otimes_k (H \otimes_k H)$. -/
theorem IsQuasitriangular.yang_baxter (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    leg12 (R : H ⊗[k] H) * leg13 (R : H ⊗[k] H) * leg23 (R : H ⊗[k] H) =
      leg23 (R : H ⊗[k] H) * leg13 (R : H ⊗[k] H) * leg12 (R : H ⊗[k] H) := by
  let swap23 : H ⊗[k] (H ⊗[k] H) →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.comm k H H).toAlgHom
  have hflip := congrArg swap23 (comul_lTensor (k := k) (R := R))
  rw [tp_eq (k := k) (fun z ↦ swap23 ((Coalgebra.comul (R := k)).lTensor H z))
      ((Coalgebra.comulOp (k := k)).lTensor H) (fun _ _ ↦ by simp) (map_add _) (fun _ _ ↦ rfl),
    map_mul, tp_eq (k := k) (fun z ↦ swap23 (leg13 z)) leg12 (fun _ _ ↦ by simp) (map_add _)
      (fun _ _ ↦ rfl),
    tp_eq (k := k) (fun z ↦ swap23 (leg12 z)) leg13 (fun _ _ ↦ by simp) (map_add _)
      (fun _ _ ↦ rfl)] at hflip
  have hinter := tp_eq (k := k)
    (fun z ↦ (Coalgebra.comulOp (k := k)).lTensor H z * leg23 (R : H ⊗[k] H))
    (fun z ↦ leg23 (R : H ⊗[k] H) * (Coalgebra.comul (R := k)).lTensor H z)
    (fun _ _ ↦ by simp [add_mul]) (fun _ _ ↦ by simp [mul_add])
    (fun a b ↦ by
      change (a ⊗ₜ[k] Coalgebra.comulOp (k := k) b) * ((1 : H) ⊗ₜ[k] (R : H ⊗[k] H)) =
        ((1 : H) ⊗ₜ[k] (R : H ⊗[k] H)) * (a ⊗ₜ[k] Coalgebra.comul (R := k) b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, comulOp_mul (k := k) (R := R) b]) (R : H ⊗[k] H)
  rw [← hflip, hinter, comul_lTensor (k := k) (R := R), mul_assoc]

/-- If $\mathcal{R}$ is a quasitriangular structure on $H$, then so is
$\mathcal{R}^{\mathrm{op}} = \tau_{H, H}(\mathcal{R})^{-1}$. -/
theorem IsQuasitriangular.quasitriangularOp (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    IsQuasitriangular k (Bialgebra.quasitriangularOp k R) where
  comulOp_mul x := by
    let uR : (H ⊗[k] H)ˣ := Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom R
    have hx := congrArg (Algebra.TensorProduct.comm k H H) (comulOp_mul (k := k) (R := R) x)
    rw [map_mul, map_mul, Coalgebra.comulOp_apply,
      show Algebra.TensorProduct.comm k H H (_root_.TensorProduct.comm k H H _) = _ from
        _root_.TensorProduct.comm_comm k H H _] at hx
    change Coalgebra.comul (R := k) x * (uR : H ⊗[k] H) =
      (uR : H ⊗[k] H) * Coalgebra.comulOp (k := k) x at hx
    change Coalgebra.comulOp (k := k) x * (↑uR⁻¹ : H ⊗[k] H) =
      (↑uR⁻¹ : H ⊗[k] H) * Coalgebra.comul x
    calc Coalgebra.comulOp (k := k) x * (↑uR⁻¹ : H ⊗[k] H)
      _ = (↑uR⁻¹ : H ⊗[k] H) * ((uR : H ⊗[k] H) * Coalgebra.comulOp (k := k) x) * ↑uR⁻¹ := by
        rw [← mul_assoc (↑uR⁻¹ : H ⊗[k] H), Units.inv_mul, one_mul]
      _ = (↑uR⁻¹ : H ⊗[k] H) * Coalgebra.comul x := by
        rw [← hx, mul_assoc (↑uR⁻¹ : H ⊗[k] H), mul_assoc (Coalgebra.comul x), Units.mul_inv,
          mul_one]
  comul_rTensor := by
    let cL := (Algebra.TensorProduct.comm k H (H ⊗[k] H)).trans
      (Algebra.TensorProduct.assoc k k k H H H)
    have h := congrArg cL (comul_lTensor_inv (k := k) R)
    rw [tp_eq (k := k) (fun z ↦ cL ((Coalgebra.comul (R := k)).lTensor H z))
        (fun z ↦ Algebra.TensorProduct.assoc k k k H H H
          ((Coalgebra.comul (R := k)).rTensor H (Algebra.TensorProduct.comm k H H z)))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun a b ↦ tp_eq (k := k) (fun w ↦ cL (a ⊗ₜ[k] w))
          (fun w ↦ Algebra.TensorProduct.assoc k k k H H H (w ⊗ₜ[k] a))
          (fun _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
          (fun _ _ ↦ rfl) (Coalgebra.comul b)), map_mul,
      tp_eq (k := k) (fun z ↦ cL (leg12 z)) (fun z ↦ leg13 (Algebra.TensorProduct.comm k H H z))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
      tp_eq (k := k) (fun z ↦ cL (leg13 z)) (fun z ↦ leg23 (Algebra.TensorProduct.comm k H H z))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)] at h
    exact h
  comul_lTensor := by
    let cR := (Algebra.TensorProduct.assoc k k k H H H).symm.trans
      (Algebra.TensorProduct.comm k (H ⊗[k] H) H)
    have h := congrArg cR (comul_rTensor_inv (k := k) R)
    rw [tp_eq (k := k)
        (fun z ↦ cR (Algebra.TensorProduct.assoc k k k H H H
          ((Coalgebra.comul (R := k)).rTensor H z)))
        (fun z ↦ (Coalgebra.comul (R := k)).lTensor H (Algebra.TensorProduct.comm k H H z))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun a b ↦ tp_eq (k := k)
          (fun w ↦ cR (Algebra.TensorProduct.assoc k k k H H H (w ⊗ₜ[k] b))) (b ⊗ₜ[k] ·)
          (fun _ _ ↦ by simp [TensorProduct.add_tmul]) (fun _ _ ↦ by simp [TensorProduct.tmul_add])
          (fun _ _ ↦ rfl) (Coalgebra.comul a)), map_mul,
      tp_eq (k := k) (fun z ↦ cR (leg23 z)) (fun z ↦ leg13 (Algebra.TensorProduct.comm k H H z))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl),
      tp_eq (k := k) (fun z ↦ cR (leg13 z)) (fun z ↦ leg12 (Algebra.TensorProduct.comm k H H z))
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)] at h
    exact h

/-- A quasitriangular structure $\mathcal{R}$ is triangular iff $\mathcal{R}^{\mathrm{op}} =
\mathcal{R}$. -/
theorem isTriangular_iff_quasitriangularOp_eq (R : (H ⊗[k] H)ˣ) [IsQuasitriangular k R] :
    IsTriangular k R ↔ quasitriangularOp k R = R := by
  let uR : (H ⊗[k] H)ˣ := Units.map (Algebra.TensorProduct.comm k H H).toAlgHom.toMonoidHom R
  rw [isTriangular_iff, and_iff_right (inferInstance : IsQuasitriangular k R)]
  change (uR : H ⊗[k] H) * (R : H ⊗[k] H) = 1 ↔ uR⁻¹ = R
  rw [← Units.val_mul, ← Units.val_one, ← Units.ext_iff, mul_eq_one_iff_inv_eq]

/-- The unit $1 \in (H \otimes_k H)^\times$ is quasitriangular iff $\Delta^{\mathrm{op}} =
\Delta$. -/
theorem isQuasitriangular_one_iff : IsQuasitriangular k (1 : (H ⊗[k] H)ˣ) ↔
    ∀ x : H, Coalgebra.comulOp (k := k) x = Coalgebra.comul x := by
  have hr : Algebra.TensorProduct.assoc k k k H H H
      ((Coalgebra.comul (R := k)).rTensor H (1 : H ⊗[k] H)) =
      leg13 (1 : H ⊗[k] H) * leg23 (1 : H ⊗[k] H) := by
    rw [← map_comulAlgHom_id_apply, map_one, map_one, map_one, map_one, mul_one]
  have hl : (Coalgebra.comul (R := k)).lTensor H (1 : H ⊗[k] H) =
      leg13 (1 : H ⊗[k] H) * leg12 (1 : H ⊗[k] H) := by
    rw [← map_id_comulAlgHom_apply, map_one, map_one, map_one, mul_one]
  simp [isQuasitriangular_iff, hr, hl]

/-- Whenever $\Delta^{\mathrm{op}} = \Delta$, $1 \in (H \otimes_k H)^\times$ is triangular. -/
theorem isTriangular_one_of_comulOp_eq
    (h : ∀ x : H, Coalgebra.comulOp (k := k) x = Coalgebra.comul x) :
    IsTriangular k (1 : (H ⊗[k] H)ˣ) := (isTriangular_iff _).mpr ⟨isQuasitriangular_one_iff.mpr h,
      by simp⟩
end Quasitriangular
end PaperLib.Bialgebra

namespace PaperLib.HopfAlgebra
open _root_.HopfAlgebra
namespace SweedlerFour
open _root_.HopfAlgebra.SweedlerFour
section Quasitriangular
variable {R : Type*} [CommRing R]
/-- Over any nontrivial commutative ring $R$, $1$ is not quasitriangular on $H_4(R)$. -/
theorem not_isQuasitriangular_one [Nontrivial R] :
    ¬ Bialgebra.IsQuasitriangular R (1 : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ) := by
  rw [Bialgebra.isQuasitriangular_one_iff]; exact fun h ↦ comm_comul_x_ne_comul_x (R := R) (h x)

/-- Unconditional negative witness: $1$ is not quasitriangular on $H_4(\mathbb{Q})$. -/
theorem not_isQuasitriangular_one_rat :
    ¬ Bialgebra.IsQuasitriangular ℚ (1 : (SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ) :=
  not_isQuasitriangular_one

section InvertibleTwo
variable [Invertible (2 : R)]
/-- Element $\mathcal{R}_{\mathrm{Sw}} = 2^{-1}(1 \otimes 1 + 1 \otimes g + g \otimes 1 -
g \otimes g)$ in $H_4(R) \otimes_R H_4(R)$. -/
@[expose] noncomputable def rMatrixElem : SweedlerFour R ⊗[R] SweedlerFour R :=
  ⅟(2 : R) • ((1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g + g ⊗ₜ[R] 1 - g ⊗ₜ[R] g)

/-- Definitional unfolding of `PaperLib.HopfAlgebra.SweedlerFour.rMatrixElem`. -/
theorem rMatrixElem_def : rMatrixElem (R := R) =
    ⅟(2 : R) • ((1 : SweedlerFour R) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g + g ⊗ₜ[R] 1 - g ⊗ₜ[R] g) := rfl

/-- Sweedler's element $\mathcal{R}_{\mathrm{Sw}}$ is involutive. -/
@[simp, grind =] theorem rMatrixElem_mul_self : rMatrixElem (R := R) * rMatrixElem = 1 := by
  rw [rMatrixElem_def, smul_mul_smul_comm]
  simp only [sub_mul, add_mul, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, g_mul_g]
  have h := invOf_smul_smul (2 : R) ((2 : R) • (1 : SweedlerFour R ⊗[R] SweedlerFour R))
  rw [← invOf_smul_smul (2 : R) (1 : SweedlerFour R ⊗[R] SweedlerFour R), ← h, ← mul_smul]
  congr 1; rw [Algebra.TensorProduct.one_def, two_smul, two_smul]; abel

/-- Sweedler's universal $R$-matrix $\mathcal{R}_{\mathrm{Sw}} \in (H_4(R) \otimes_R H_4(R))^\times$
when $2 \in R^\times$. -/
@[expose] noncomputable def rMatrixUnit : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ :=
  ⟨rMatrixElem (R := R), rMatrixElem (R := R), rMatrixElem_mul_self, rMatrixElem_mul_self⟩

/-- Underlying tensor element of `PaperLib.HopfAlgebra.SweedlerFour.rMatrixUnit`. -/
@[simp, grind =] theorem val_rMatrixUnit :
    (rMatrixUnit (R := R) : SweedlerFour R ⊗[R] SweedlerFour R) = rMatrixElem (R := R) := rfl

/-- Inverse of `PaperLib.HopfAlgebra.SweedlerFour.rMatrixUnit` equals itself. -/
@[simp, grind =] theorem inv_rMatrixUnit : (rMatrixUnit (R := R))⁻¹ = rMatrixUnit (R := R) := rfl

/-- Over any nontrivial commutative ring $R$ with $2 \in R^\times$, `rMatrixUnit ≠ 1`. -/
theorem rMatrixUnit_ne_one [Nontrivial R] : rMatrixUnit (R := R) ≠ 1 := by
  intro h
  have hφ := congrArg (fun u : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ ↦
    _root_.TensorProduct.lid R R (_root_.TensorProduct.map cgHom cgHom (u : _))) h
  simp only [val_rMatrixUnit, rMatrixElem, Units.val_one, Algebra.TensorProduct.one_def, map_smul,
    map_sub, map_add, _root_.TensorProduct.map_tmul, _root_.TensorProduct.lid_tmul, cgHom_apply,
    one_cg, g_cg, smul_eq_mul, mul_zero, mul_one, add_zero, zero_sub, mul_neg] at hφ
  exact Invertible.ne_zero (⅟(2 : R)) (by simpa using congrArg Neg.neg hφ)

/-- Sweedler's $\mathcal{R}_{\mathrm{Sw}}$ is a triangular structure on $H_4(R)$ when
$2 \in R^\times$. -/
instance isTriangular_rMatrixUnit : Bialgebra.IsTriangular R (rMatrixUnit (R := R)) where
  comulOp_mul z := by
    have h1 : Coalgebra.comulOp (k := R) (1 : SweedlerFour R) * rMatrixElem =
        rMatrixElem * Coalgebra.comul 1 := by
      rw [Coalgebra.comulOp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        _root_.TensorProduct.comm_tmul, ← Algebra.TensorProduct.one_def, one_mul, mul_one]
    have hg : Coalgebra.comulOp (k := R) (g : SweedlerFour R) * rMatrixElem =
        rMatrixElem * Coalgebra.comul g := by
      rw [Coalgebra.comulOp_apply, comul_g, _root_.TensorProduct.comm_tmul, rMatrixElem_def,
        mul_smul_comm, smul_mul_assoc]
      congr 1; simp only [sub_mul, add_mul, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, g_mul_g]
    have hx : Coalgebra.comulOp (k := R) (x : SweedlerFour R) * rMatrixElem =
        rMatrixElem * Coalgebra.comul x := by
      rw [Coalgebra.comulOp_apply, comul_x, map_add, _root_.TensorProduct.comm_tmul,
        _root_.TensorProduct.comm_tmul, rMatrixElem_def, mul_smul_comm, smul_mul_assoc]
      congr 1; simp only [sub_mul, add_mul, mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, TensorProduct.tmul_neg,
        TensorProduct.neg_tmul]; abel
    have hgx : Coalgebra.comulOp (k := R) (gx : SweedlerFour R) * rMatrixElem =
        rMatrixElem * Coalgebra.comul gx := by
      have hcop : Coalgebra.comulOp (k := R) (g * x : SweedlerFour R) =
          Coalgebra.comulOp g * Coalgebra.comulOp x := by
        change (Algebra.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R)).toAlgHom
          (Bialgebra.comulAlgHom R (SweedlerFour R) (g * x)) = _
        rw [map_mul, map_mul]; rfl
      rw [← g_mul_x, hcop, Bialgebra.comul_mul, mul_assoc, hx, ← mul_assoc, hg, mul_assoc]
    change Coalgebra.comulOp (k := R) z * rMatrixElem = rMatrixElem * Coalgebra.comul z
    rw [← basis_decomp z]
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, hg, hx, hgx]
  comul_rTensor := by
    rw [val_rMatrixUnit, rMatrixElem_def, map_smul, map_smul, map_smul, map_smul,
      smul_mul_smul_comm]
    simp only [map_sub, map_add, LinearMap.rTensor_tmul, Bialgebra.comul_one, comul_g,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, Bialgebra.leg13_tmul,
      Bialgebra.leg23_tmul, sub_mul, add_mul, mul_sub, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g]
    rw [← invOf_smul_smul (2 : R)
      ((1 : SweedlerFour R) ⊗ₜ[R] (1 ⊗ₜ[R] 1) + 1 ⊗ₜ (1 ⊗ₜ g) + g ⊗ₜ (g ⊗ₜ 1) - g ⊗ₜ (g ⊗ₜ g)),
      ← mul_smul]; congr 1; rw [two_smul]; abel
  comul_lTensor := by
    rw [val_rMatrixUnit, rMatrixElem_def, map_smul, map_smul, map_smul, smul_mul_smul_comm]
    simp only [map_sub, map_add, LinearMap.lTensor_tmul, Bialgebra.comul_one, comul_g,
      Algebra.TensorProduct.one_def, Bialgebra.leg13_tmul, Bialgebra.leg12_tmul, sub_mul, add_mul,
      mul_sub, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g]
    rw [← invOf_smul_smul (2 : R)
      ((1 : SweedlerFour R) ⊗ₜ[R] (1 ⊗ₜ[R] 1) + 1 ⊗ₜ (g ⊗ₜ g) + g ⊗ₜ (1 ⊗ₜ 1) - g ⊗ₜ (g ⊗ₜ g)),
      ← mul_smul]; congr 1; rw [two_smul]; abel
  comm_mul_self := by
    rw [val_rMatrixUnit]
    have hc : Algebra.TensorProduct.comm R (SweedlerFour R) (SweedlerFour R) rMatrixElem =
        rMatrixElem := by
      rw [rMatrixElem_def, map_smul]; congr 1
      simp only [map_sub, map_add, Algebra.TensorProduct.comm_tmul]; abel
    rw [hc, rMatrixElem_mul_self]
end InvertibleTwo
/-- Unconditional positive witness over $\mathbb{Q}$: $\mathcal{R}_{\mathrm{Sw}}$ on
$H_4(\mathbb{Q})$ is a nontrivial triangular structure. -/
theorem isTriangular_rMatrixUnit_rat :
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
    Bialgebra.IsTriangular ℚ (rMatrixUnit (R := ℚ)) ∧ rMatrixUnit (R := ℚ) ≠ 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨isTriangular_rMatrixUnit, rMatrixUnit_ne_one⟩
end Quasitriangular
end SweedlerFour

section Antipode
variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
private noncomputable def mul12 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H).rTensor H ∘ₗ (Algebra.TensorProduct.assoc k k k H H H).symm.toLinearMap

private noncomputable def mul23 : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H := (LinearMap.mul' k H).lTensor H

/-- On a $k$-Hopf algebra $H$, $(S \otimes \mathrm{id}_H)(\mathcal{R}) = \mathcal{R}^{-1}$. -/
@[simp, grind =]
theorem map_antipode_id_rMatrix (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R] :
    _root_.TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id (R : H ⊗[k] H) =
      (↑R⁻¹ : H ⊗[k] H) := by
  let s1 := _root_.TensorProduct.map (HopfAlgebra.antipode k (A := H))
    (LinearMap.id (R := k) (M := H ⊗[k] H))
  have hl := Bialgebra.tp_eq (k := k)
    (fun z ↦ mul12 (s1 (Algebra.TensorProduct.assoc k k k H H H
      ((Coalgebra.comul (R := k)).rTensor H z))))
    (fun z ↦ (1 : H) ⊗ₜ[k] _root_.TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H z))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun a b ↦ (Bialgebra.tp_eq (k := k)
      (fun w ↦ mul12 (s1 (Algebra.TensorProduct.assoc k k k H H H (w ⊗ₜ[k] b))))
      (fun w ↦ LinearMap.mul' k H ((HopfAlgebra.antipode k).rTensor H w) ⊗ₜ[k] b)
      (fun _ _ ↦ by simp [TensorProduct.add_tmul]) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ ↦ rfl) (Coalgebra.comul a)).trans <| by
        simp [HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]) (R : H ⊗[k] H)
  have hr := Bialgebra.tp_eq₂ (k := k)
    (fun u v : H ⊗[k] H ↦ mul12 (s1 (Bialgebra.leg13 u * Bialgebra.leg23 v)))
    (fun u v : H ⊗[k] H ↦ _root_.TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id u * v)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ mul_add _ _ _)
    (fun _ _ _ _ ↦ by simp [s1, mul12, Algebra.TensorProduct.tmul_mul_tmul])
  have h := congrArg (fun w ↦ mul12 (s1 w)) (Bialgebra.IsQuasitriangular.comul_rTensor (R := R))
  rw [hl, Bialgebra.IsQuasitriangular.lid_counit_rTensor (k := k) R,
    ← Algebra.TensorProduct.one_def, hr] at h
  rw [← mul_one (_root_.TensorProduct.map _ _ _), ← Units.mul_inv R, ← mul_assoc, ← h, one_mul]

/-- On a $k$-Hopf algebra $H$, $(\mathrm{id}_H \otimes S)(\mathcal{R}^{-1}) = \mathcal{R}$. -/
@[simp, grind =] theorem map_id_antipode_rMatrix_inv (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] :
    _root_.TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) (↑R⁻¹ : H ⊗[k] H) =
      (R : H ⊗[k] H) := by
  let s3 := _root_.TensorProduct.map (LinearMap.id (R := k) (M := H))
    (_root_.TensorProduct.map (LinearMap.id (R := k) (M := H)) (HopfAlgebra.antipode k (A := H)))
  have hl := Bialgebra.tp_eq (k := k) (fun z ↦ mul23 (s3 ((Coalgebra.comul (R := k)).lTensor H z)))
    (fun z ↦ _root_.TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H z) ⊗ₜ[k] (1 : H))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun a b ↦ (Bialgebra.tp_eq (k := k) (fun w ↦ mul23 (s3 (a ⊗ₜ[k] w)))
      (fun w ↦ a ⊗ₜ[k] LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H w))
      (fun _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ ↦ by simp [TensorProduct.tmul_add])
      (fun _ _ ↦ rfl) (Coalgebra.comul b)).trans <| by
        simp [HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']) (↑R⁻¹ : H ⊗[k] H)
  have hr := Bialgebra.tp_eq₂ (k := k)
    (fun u v : H ⊗[k] H ↦ mul23 (s3 (Bialgebra.leg12 u * Bialgebra.leg13 v)))
    (fun u v : H ⊗[k] H ↦ u * _root_.TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) v)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ add_mul _ _ _)
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ _ ↦ by simp [s3, mul23, Algebra.TensorProduct.tmul_mul_tmul])
  have h := congrArg (fun w ↦ mul23 (s3 w)) (Bialgebra.IsQuasitriangular.comul_lTensor_inv R)
  rw [hl, Bialgebra.IsQuasitriangular.rid_counit_lTensor_inv (k := k) R,
    ← Algebra.TensorProduct.one_def, hr] at h
  rw [← one_mul (_root_.TensorProduct.map _ _ _), ← Units.mul_inv R, mul_assoc, ← h, mul_one]

/-- On a $k$-Hopf algebra $H$, $(S \otimes S)(\mathcal{R}) = \mathcal{R}$. -/
@[simp, grind =] theorem map_antipode_antipode_rMatrix (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] :
    _root_.TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) (R : H ⊗[k] H) =
      (R : H ⊗[k] H) :=
  (Bialgebra.tp_eq (k := k)
    (_root_.TensorProduct.map (HopfAlgebra.antipode k (A := H)) (HopfAlgebra.antipode k (A := H)))
    (fun z ↦ _root_.TensorProduct.map (LinearMap.id (R := k) (M := H))
      (HopfAlgebra.antipode k (A := H))
      (_root_.TensorProduct.map (HopfAlgebra.antipode k (A := H)) LinearMap.id z))
    (map_add _) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) (R : H ⊗[k] H)).trans <|
    (congrArg _ (map_antipode_id_rMatrix R)).trans (map_id_antipode_rMatrix_inv R)

/-- On a $k$-Hopf algebra $H$, $(S \otimes S)(\mathcal{R}^{-1}) = \mathcal{R}^{-1}$. -/
@[simp, grind =] theorem map_antipode_antipode_rMatrix_inv (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] :
    _root_.TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) (↑R⁻¹ : H ⊗[k] H) =
      (↑R⁻¹ : H ⊗[k] H) := by
  let ss := _root_.TensorProduct.map (HopfAlgebra.antipode k (A := H))
    (HopfAlgebra.antipode k (A := H))
  have nanti := Bialgebra.tp_eq₂ (k := k)
    (fun u v : H ⊗[k] H ↦ ss (u * v)) (fun u v : H ⊗[k] H ↦ ss v * ss u)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ _ ↦ by simp [ss, Algebra.TensorProduct.tmul_mul_tmul,
      HopfAlgebra.antipode_mul_antidistrib])
  have hprod := congrArg ss (Units.inv_mul R)
  rw [nanti, map_antipode_antipode_rMatrix, Algebra.TensorProduct.one_def,
    _root_.TensorProduct.map_tmul, HopfAlgebra.antipode_one, ← Algebra.TensorProduct.one_def]
    at hprod
  rw [← one_mul (ss _), ← Units.inv_mul R, mul_assoc, hprod, mul_one]
end Antipode
end PaperLib.HopfAlgebra

namespace PaperLib.BialgebraModule
open TauCeti.BialgebraModule
section Braiding
variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
  (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
private lemma comm_tensorPairAction {A B M N : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommMonoid N] [Module k N] [Module B N] [IsScalarTower k B N]
    (u : A ⊗[k] B) (z : M ⊗[k] N) :
    _root_.TensorProduct.comm k M N (tensorPairAction k M N u z) =
      tensorPairAction k N M (Algebra.TensorProduct.comm k A B u)
        (_root_.TensorProduct.comm k M N z) :=
  Bialgebra.tp_eq₂ (k := k)
    (fun (u : A ⊗[k] B) (z : M ⊗[k] N) ↦
      _root_.TensorProduct.comm k M N (tensorPairAction k M N u z))
    (fun u z ↦ tensorPairAction k N M (Algebra.TensorProduct.comm k A B u)
      (_root_.TensorProduct.comm k M N z))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) u z
variable (M N : Type*) [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommMonoid N] [Module k N] [Module H N] [IsScalarTower k H N]
/-- The $H$-linear braiding equivalence $c^{\mathcal{R}}_{M, N} : M \otimes^H_k N \xrightarrow{\sim}
N \otimes^H_k M$ sending $z \mapsto \tau_{M, N}(\mathcal{R} \cdot z)$. -/
@[expose] noncomputable def quasitriangularBraiding : Tensor k H M N ≃ₗ[H] Tensor k H N M where
  toFun z := (tensorEquiv k H N M).symm (_root_.TensorProduct.comm k M N
    (tensorPairAction k M N (R : H ⊗[k] H) (tensorEquiv k H M N z)))
  invFun w := (tensorEquiv k H M N).symm (tensorPairAction k M N (↑R⁻¹ : H ⊗[k] H)
    (_root_.TensorProduct.comm k N M (tensorEquiv k H N M w)))
  map_add' _ _ := by simp only [map_add]
  map_smul' h z := (tensorEquiv k H N M).injective <| by
    simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply, tensorEquiv_smul, tensorAction_apply]
    change _root_.TensorProduct.comm k M N
        ((tensorPairAction k M N (R : H ⊗[k] H) *
            tensorPairAction k M N (Coalgebra.comul h)) (tensorEquiv k H M N z)) =
      tensorPairAction k N M (Coalgebra.comul h) (_root_.TensorProduct.comm k M N
        (tensorPairAction k M N (R : H ⊗[k] H) (tensorEquiv k H M N z)))
    rw [← map_mul, ← Bialgebra.IsQuasitriangular.comulOp_mul (k := k), map_mul,
      mul_apply_eq_comp, comm_tensorPairAction, Coalgebra.comulOp_apply,
      show Algebra.TensorProduct.comm k H H (_root_.TensorProduct.comm k H H _) = _ from
        _root_.TensorProduct.comm_comm k H H _]
  left_inv z := (tensorEquiv k H M N).injective <| by
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      ← _root_.TensorProduct.comm_symm, LinearEquiv.symm_apply_apply, ← mul_apply_eq_comp,
      ← map_mul, Units.inv_mul, map_one, one_apply_eq_self]
  right_inv w := (tensorEquiv k H N M).injective <| by
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← mul_apply_eq_comp, ← map_mul,
      Units.mul_inv, map_one, one_apply_eq_self, ← _root_.TensorProduct.comm_symm,
      LinearEquiv.symm_apply_apply]

/-- Pointwise action of `quasitriangularBraiding R M N`. -/
theorem quasitriangularBraiding_def (z : Tensor k H M N) :
    quasitriangularBraiding R M N z = (tensorEquiv k H N M).symm (_root_.TensorProduct.comm k M N
      (tensorPairAction k M N (R : H ⊗[k] H) (tensorEquiv k H M N z))) := rfl

/-- Action of `tensorEquiv k H N M` after `quasitriangularBraiding R M N`. -/
@[simp, grind =] theorem tensorEquiv_quasitriangularBraiding (z : Tensor k H M N) :
    tensorEquiv k H N M (quasitriangularBraiding R M N z) = _root_.TensorProduct.comm k M N
      (tensorPairAction k M N (R : H ⊗[k] H) (tensorEquiv k H M N z)) := by
  rw [quasitriangularBraiding_def, LinearEquiv.apply_symm_apply]

/-- Pointwise action of `(quasitriangularBraiding R M N).symm`. -/
theorem quasitriangularBraiding_symm_def (w : Tensor k H N M) :
    (quasitriangularBraiding R M N).symm w = (tensorEquiv k H M N).symm
      (tensorPairAction k M N (↑R⁻¹ : H ⊗[k] H)
        (_root_.TensorProduct.comm k N M (tensorEquiv k H N M w))) := rfl

/-- Action of `tensorEquiv k H M N` after `(quasitriangularBraiding R M N).symm`. -/
@[simp, grind =] theorem tensorEquiv_quasitriangularBraiding_symm (w : Tensor k H N M) :
    tensorEquiv k H M N ((quasitriangularBraiding R M N).symm w) =
      tensorPairAction k M N (↑R⁻¹ : H ⊗[k] H)
        (_root_.TensorProduct.comm k N M (tensorEquiv k H N M w)) := by
  rw [quasitriangularBraiding_symm_def, LinearEquiv.apply_symm_apply]

section Naturality
variable {M N} {M' N' : Type*}
  [AddCommMonoid M'] [Module k M'] [Module H M'] [IsScalarTower k H M']
  [AddCommMonoid N'] [Module k N'] [Module H N'] [IsScalarTower k H N']
/-- Naturality of `quasitriangularBraiding` with respect to $H$-linear maps in both arguments. -/
theorem quasitriangularBraiding_natural (f : M →ₗ[H] M') (g : N →ₗ[H] N') :
    (quasitriangularBraiding R M' N').toLinearMap.comp (tensorMap k H f g) =
      (tensorMap k H g f).comp (quasitriangularBraiding R M N).toLinearMap := by
  ext z; apply (tensorEquiv k H N' M').injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorEquiv_quasitriangularBraiding,
    tensorEquiv_tensorMap]
  rw [← tensorPairAction_natural k f g]
  exact Bialgebra.tp_eq (k := k)
    (fun w ↦ _root_.TensorProduct.comm k M' N'
      (_root_.TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) w))
    (fun w ↦ _root_.TensorProduct.map (g.restrictScalars k) (f.restrictScalars k)
      (_root_.TensorProduct.comm k M N w))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl) _

/-- Pointwise naturality of `quasitriangularBraiding` with respect to `tensorMap`. -/
theorem quasitriangularBraiding_tensorMap (f : M →ₗ[H] M') (g : N →ₗ[H] N') (z : Tensor k H M N) :
    quasitriangularBraiding R M' N' (tensorMap k H f g z) =
      tensorMap k H g f (quasitriangularBraiding R M N z) :=
  LinearMap.congr_fun (quasitriangularBraiding_natural R f g) z
end Naturality

section Coherence
variable (P : Type*) [AddCommMonoid P] [Module k P] [Module H P] [IsScalarTower k H P]
private noncomputable def tripleAction :
    H ⊗[k] (H ⊗[k] H) →ₐ[k] Module.End k (M ⊗[k] (N ⊗[k] P)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M) (tensorPairAction k N P))

private lemma tripleAction_tmul (a b c : H) (m : M) (n : N) (p : P) :
    tripleAction (k := k) M N P (a ⊗ₜ[k] (b ⊗ₜ[k] c)) (m ⊗ₜ[k] (n ⊗ₜ[k] p)) =
      (a • m) ⊗ₜ[k] ((b • n) ⊗ₜ[k] (c • p)) := by
  rw [tripleAction, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, Algebra.lsmul_coe,
    tensorPairAction_tmul]

/-- First (forward) hexagon identity for `quasitriangularBraiding` against `assoc`. -/
theorem quasitriangularBraiding_hexagon_forward :
    ((assoc k H M N P).trans (quasitriangularBraiding R M (Tensor k H N P))).trans
        (assoc k H N P M) =
      ((tensorCongr k H (quasitriangularBraiding R M N) (LinearEquiv.refl H P)).trans
        (assoc k H N M P)).trans
        (tensorCongr k H (LinearEquiv.refl H N) (quasitriangularBraiding R M P)) := by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun z p ↦ ?_)
  induction z using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [add_tmul, map_add, hx, hy]
  | htmul m n =>
    let unbox : Tensor k H N (Tensor k H P M) ≃ₗ[k] N ⊗[k] (P ⊗[k] M) :=
      (tensorEquiv k H N (Tensor k H P M)).trans
        (_root_.TensorProduct.congr (LinearEquiv.refl k N) (tensorEquiv k H P M))
    apply unbox.injective
    let cyc := (_root_.TensorProduct.assoc k N P M).toLinearMap ∘ₗ
      (_root_.TensorProduct.comm k M (N ⊗[k] P)).toLinearMap
    have hmap := Bialgebra.tp_eq (k := k)
      (fun w ↦ unbox (assoc k H N P M ((tensorEquiv k H (Tensor k H N P) M).symm
        (_root_.TensorProduct.comm k M (Tensor k H N P) w))))
      (fun w ↦ cyc (_root_.TensorProduct.map LinearMap.id (tensorEquiv k H N P).toLinearMap w))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun _ x' ↦ by
        induction x' using Tensor.inductionOn with
        | hadd _ _ hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | htmul _ _ => simp [unbox, cyc]
    have hact := Bialgebra.tp_eq (k := k)
      (fun u : H ⊗[k] H ↦ _root_.TensorProduct.map LinearMap.id (tensorEquiv k H N P).toLinearMap
        (tensorPairAction k M (Tensor k H N P) u (m ⊗ₜ[k] tmul k H n p)))
      (fun u : H ⊗[k] H ↦ tripleAction M N P ((Coalgebra.comul (R := k)).lTensor H u)
        (m ⊗ₜ[k] (n ⊗ₜ[k] p)))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun a b ↦ by
        simp only [tensorPairAction_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, tensorEquiv_smul, tensorAction_apply, tensorEquiv_tmul,
          LinearMap.lTensor_tmul]
        exact Bialgebra.tp_eq (k := k)
          (fun w : H ⊗[k] H ↦ (a • m) ⊗ₜ[k] tensorPairAction k N P w (n ⊗ₜ[k] p))
          (fun w : H ⊗[k] H ↦ tripleAction M N P (a ⊗ₜ[k] w) (m ⊗ₜ[k] (n ⊗ₜ[k] p)))
          (fun _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ ↦ by simp [TensorProduct.tmul_add])
          (fun _ _ ↦ by simp [tripleAction_tmul]) (Coalgebra.comul b)) (R : H ⊗[k] H)
    have hrhs := (Bialgebra.tp_eq₂ (k := k)
      (fun u v : H ⊗[k] H ↦ cyc (tripleAction M N P (Bialgebra.leg13 u * Bialgebra.leg12 v)
        (m ⊗ₜ[k] (n ⊗ₜ[k] p))))
      (fun u v : H ⊗[k] H ↦ _root_.TensorProduct.map LinearMap.id
        ((_root_.TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P u)
        (_root_.TensorProduct.assoc k N M P
          (_root_.TensorProduct.comm k M N (tensorPairAction k M N v (m ⊗ₜ[k] n)) ⊗ₜ[k] p)))
      (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [LinearMap.comp_add, TensorProduct.map_add_right])
      (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
      (fun _ _ _ _ ↦ by
        rw [Bialgebra.leg13_tmul, Bialgebra.leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tripleAction_tmul]
        simp [cyc, mul_smul]) (R : H ⊗[k] H) (R : H ⊗[k] H)).trans
      (Bialgebra.tp_eq (k := k)
        (fun w ↦ unbox (tensorCongr k H (LinearEquiv.refl H N) (quasitriangularBraiding R M P)
          (assoc k H N M P (tmul k H ((tensorEquiv k H N M).symm w) p))))
        (fun w ↦ _root_.TensorProduct.map LinearMap.id
          ((_root_.TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P (R : H ⊗[k] H))
          (_root_.TensorProduct.assoc k N M P (w ⊗ₜ[k] p)))
        (fun _ _ ↦ by simp [add_tmul]) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
        (fun _ _ ↦ by simp [unbox, tensorCongr_tmul]) _).symm
    change unbox (assoc k H N P M (quasitriangularBraiding R M _
        (assoc k H M N P (tmul k H (tmul k H m n) p)))) =
      unbox (tensorCongr k H (LinearEquiv.refl H N) (quasitriangularBraiding R M P)
        (assoc k H N M P (tensorCongr k H (quasitriangularBraiding R M N) (LinearEquiv.refl H P)
          (tmul k H (tmul k H m n) p))))
    rw [assoc_tmul, quasitriangularBraiding_def, tensorEquiv_tmul, hmap, hact,
      Bialgebra.IsQuasitriangular.comul_lTensor (k := k) (R := R), hrhs,
      tensorCongr_tmul, LinearEquiv.refl_apply, quasitriangularBraiding_def, tensorEquiv_tmul]

/-- Second (reverse) hexagon identity for `quasitriangularBraiding` against `assoc`. -/
theorem quasitriangularBraiding_hexagon_reverse :
    ((assoc k H M N P).symm.trans (quasitriangularBraiding R (Tensor k H M N) P)).trans
        (assoc k H P M N).symm =
      ((tensorCongr k H (LinearEquiv.refl H M) (quasitriangularBraiding R N P)).trans
        (assoc k H M P N).symm).trans
        (tensorCongr k H (quasitriangularBraiding R M P) (LinearEquiv.refl H N)) := by
  refine LinearEquiv.toLinearMap_injective (Tensor.ext fun m z ↦ ?_)
  induction z using Tensor.inductionOn with
  | hadd _ _ hx hy => simp only [tmul_add, map_add, hx, hy]
  | htmul n p =>
    let unbox : Tensor k H (Tensor k H P M) N ≃ₗ[k] (P ⊗[k] M) ⊗[k] N :=
      (tensorEquiv k H (Tensor k H P M) N).trans
        (_root_.TensorProduct.congr (tensorEquiv k H P M) (LinearEquiv.refl k N))
    apply unbox.injective
    let cyc := (_root_.TensorProduct.assoc k P M N).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.comm k (M ⊗[k] N) P).toLinearMap ∘ₗ
      (_root_.TensorProduct.assoc k M N P).symm.toLinearMap
    have hmap := Bialgebra.tp_eq (k := k)
      (fun w ↦ unbox ((assoc k H P M N).symm ((tensorEquiv k H P (Tensor k H M N)).symm
        (_root_.TensorProduct.comm k (Tensor k H M N) P w))))
      (fun w ↦ cyc (_root_.TensorProduct.assoc k M N P
        (_root_.TensorProduct.map (tensorEquiv k H M N).toLinearMap LinearMap.id w)))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun x' _ ↦ by
        induction x' using Tensor.inductionOn with
        | hadd _ _ hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
        | htmul _ _ => simp [unbox, cyc]
    have hact := Bialgebra.tp_eq (k := k)
      (fun u : H ⊗[k] H ↦ _root_.TensorProduct.assoc k M N P
        (_root_.TensorProduct.map (tensorEquiv k H M N).toLinearMap LinearMap.id
          (tensorPairAction k (Tensor k H M N) P u (tmul k H m n ⊗ₜ[k] p))))
      (fun u : H ⊗[k] H ↦ tripleAction M N P
        (Algebra.TensorProduct.assoc k k k H H H ((Coalgebra.comul (R := k)).rTensor H u))
        (m ⊗ₜ[k] (n ⊗ₜ[k] p)))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun a b ↦ by
        simp only [tensorPairAction_tmul, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
          LinearEquiv.coe_coe, tensorEquiv_smul, tensorAction_apply, tensorEquiv_tmul,
          LinearMap.rTensor_tmul]
        exact Bialgebra.tp_eq (k := k)
          (fun w : H ⊗[k] H ↦ _root_.TensorProduct.assoc k M N P
            (tensorPairAction k M N w (m ⊗ₜ[k] n) ⊗ₜ[k] (b • p)))
          (fun w : H ⊗[k] H ↦ tripleAction M N P (Algebra.TensorProduct.assoc k k k H H H
            (w ⊗ₜ[k] b)) (m ⊗ₜ[k] (n ⊗ₜ[k] p)))
          (fun _ _ ↦ by simp [TensorProduct.add_tmul]) (fun _ _ ↦ by simp [TensorProduct.add_tmul])
          (fun _ _ ↦ by simp [tripleAction_tmul]) (Coalgebra.comul a)) (R : H ⊗[k] H)
    have hrhs := (Bialgebra.tp_eq₂ (k := k)
      (fun u v : H ⊗[k] H ↦ cyc (tripleAction M N P (Bialgebra.leg13 u * Bialgebra.leg23 v)
        (m ⊗ₜ[k] (n ⊗ₜ[k] p))))
      (fun u v : H ⊗[k] H ↦ _root_.TensorProduct.map
        ((_root_.TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P u) LinearMap.id
        ((_root_.TensorProduct.assoc k M P N).symm
          (m ⊗ₜ[k] _root_.TensorProduct.comm k N P (tensorPairAction k N P v (n ⊗ₜ[k] p)))))
      (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [LinearMap.comp_add, TensorProduct.map_add_left])
      (fun _ _ _ _ ↦ by simp [mul_add]) (fun _ _ _ _ ↦ by simp [TensorProduct.tmul_add])
      (fun _ _ _ _ ↦ by
        rw [Bialgebra.leg13_tmul, Bialgebra.leg23_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, tripleAction_tmul]
        simp [cyc, mul_smul]) (R : H ⊗[k] H) (R : H ⊗[k] H)).trans
      (Bialgebra.tp_eq (k := k)
        (fun w ↦ unbox (tensorCongr k H (quasitriangularBraiding R M P) (LinearEquiv.refl H N)
          ((assoc k H M P N).symm (tmul k H m ((tensorEquiv k H P N).symm w)))))
        (fun w ↦ _root_.TensorProduct.map
          ((_root_.TensorProduct.comm k M P).toLinearMap ∘ₗ tensorPairAction k M P (R : H ⊗[k] H))
          LinearMap.id ((_root_.TensorProduct.assoc k M P N).symm (m ⊗ₜ[k] w)))
        (fun _ _ ↦ by simp [tmul_add]) (fun _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ ↦ by simp [unbox, tensorCongr_tmul]) _).symm
    change unbox ((assoc k H P M N).symm
        (quasitriangularBraiding R _ P ((assoc k H M N P).symm (tmul k H m (tmul k H n p))))) =
      unbox (tensorCongr k H (quasitriangularBraiding R M P) (LinearEquiv.refl H N)
        ((assoc k H M P N).symm (tensorCongr k H (LinearEquiv.refl H M)
          (quasitriangularBraiding R N P) (tmul k H m (tmul k H n p)))))
    rw [assoc_symm_tmul, quasitriangularBraiding_def, tensorEquiv_tmul, hmap, hact,
      Bialgebra.IsQuasitriangular.comul_rTensor (k := k) (R := R), hrhs,
      tensorCongr_tmul, LinearEquiv.refl_apply, quasitriangularBraiding_def, tensorEquiv_tmul]
end Coherence
/-- Double braiding $c^{\mathcal{R}}_{N, M} \circ c^{\mathcal{R}}_{M, N}$ acts via the monodromy
unit $\mathcal{Q} = \tau_{H, H}(\mathcal{R}) \cdot \mathcal{R}$. -/
theorem quasitriangularBraiding_quasitriangularBraiding_apply (z : Tensor k H M N) :
    quasitriangularBraiding R N M (quasitriangularBraiding R M N z) = (tensorEquiv k H M N).symm
      (tensorPairAction k M N (Bialgebra.monodromyUnit k R : H ⊗[k] H)
        (tensorEquiv k H M N z)) := by
  apply (tensorEquiv k H M N).injective
  rw [tensorEquiv_quasitriangularBraiding, tensorEquiv_quasitriangularBraiding,
    LinearEquiv.apply_symm_apply, comm_tensorPairAction, Bialgebra.val_monodromyUnit, map_mul,
    mul_apply_eq_comp, ← _root_.TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]

/-- When $\mathcal{R}$ is triangular, the double braiding is the identity map. -/
@[simp, grind =] theorem quasitriangularBraiding_quasitriangularBraiding_of_isTriangular
    {R : (H ⊗[k] H)ˣ} [Bialgebra.IsTriangular k R] (z : Tensor k H M N) :
    quasitriangularBraiding R N M (quasitriangularBraiding R M N z) = z := by
  rw [quasitriangularBraiding_quasitriangularBraiding_apply,
    Bialgebra.monodromyUnit_eq_one_of_isTriangular, Units.val_one, map_one, one_apply_eq_self,
    LinearEquiv.symm_apply_apply]
end Braiding
end PaperLib.BialgebraModule

namespace PaperLib
open TauCeti TauCeti.BialgebraModule PaperLib.BialgebraModule
universe u v

namespace HopfModuleCat
open TauCeti.HopfModuleCat
section Quasitriangular
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
/-- The categorical braiding isomorphism $X \otimes Y \cong Y \otimes X$ in `HopfModuleCat k H`. -/
@[expose] noncomputable def quasitriangularBraidingIso (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : HopfModuleCat k H) : X ⊗ Y ≅ Y ⊗ X :=
  (quasitriangularBraiding R X Y).toModuleIso

/-- Forward underlying linear map of `quasitriangularBraidingIso R X Y`. -/
@[simp] theorem quasitriangularBraidingIso_hom_hom (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : HopfModuleCat k H) :
    (quasitriangularBraidingIso R X Y).hom.hom = (quasitriangularBraiding R X Y).toLinearMap := rfl

/-- Inverse underlying linear map of `quasitriangularBraidingIso R X Y`. -/
@[simp] theorem quasitriangularBraidingIso_inv_hom (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : HopfModuleCat k H) :
    (quasitriangularBraidingIso R X Y).inv.hom =
      (quasitriangularBraiding R X Y).symm.toLinearMap := rfl

/-- Braided monoidal category structure on `TauCeti.HopfModuleCat k H` induced by $\mathcal{R}$. -/
@[expose, instance_reducible] noncomputable def braidedCategoryOfQuasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] : BraidedCategory (HopfModuleCat k H) where
  braiding := quasitriangularBraidingIso R
  braiding_naturality_right X _ _ f :=
    hom_ext (quasitriangularBraiding_natural R (LinearMap.id : X →ₗ[H] X) f.hom)
  braiding_naturality_left f Z :=
    hom_ext (quasitriangularBraiding_natural R f.hom (LinearMap.id : Z →ₗ[H] Z))
  hexagon_forward X Y Z := hom_ext <| by
    have h := congrArg LinearEquiv.toLinearMap
      (quasitriangularBraiding_hexagon_forward R (X : Type u) (Y : Type u) (Z : Type u))
    simp only [LinearEquiv.coe_trans, toLinearMap_tensorCongr,
      show (LinearEquiv.refl H (Z : Type u)).toLinearMap = LinearMap.id from rfl,
      show (LinearEquiv.refl H (Y : Type u)).toLinearMap = LinearMap.id from rfl] at h
    simp only [TauCeti.HopfModuleCat.hom_comp, associator_hom_hom,
      quasitriangularBraidingIso_hom_hom, whiskerRight_hom, whiskerLeft_hom]; exact h
  hexagon_reverse X Y Z := hom_ext <| by
    have h := congrArg LinearEquiv.toLinearMap
      (quasitriangularBraiding_hexagon_reverse R (X : Type u) (Y : Type u) (Z : Type u))
    simp only [LinearEquiv.coe_trans, toLinearMap_tensorCongr,
      show (LinearEquiv.refl H (X : Type u)).toLinearMap = LinearMap.id from rfl,
      show (LinearEquiv.refl H (Y : Type u)).toLinearMap = LinearMap.id from rfl] at h
    simp only [TauCeti.HopfModuleCat.hom_comp, associator_inv_hom,
      quasitriangularBraidingIso_hom_hom, whiskerRight_hom, whiskerLeft_hom]; exact h

/-- Forward underlying linear map of the categorical braiding on `HopfModuleCat k H`. -/
@[simp] theorem braiding_hom_hom_of_quasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : HopfModuleCat k H) :
    (@BraidedCategory.braiding (HopfModuleCat k H) _ _
      (braidedCategoryOfQuasitriangular R) X Y).hom.hom =
      (quasitriangularBraiding R X Y).toLinearMap := rfl

/-- Inverse underlying linear map of the categorical braiding on `HopfModuleCat k H`. -/
@[simp] theorem braiding_inv_hom_of_quasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : HopfModuleCat k H) :
    (@BraidedCategory.braiding (HopfModuleCat k H) _ _
      (braidedCategoryOfQuasitriangular R) X Y).inv.hom =
      (quasitriangularBraiding R X Y).symm.toLinearMap := rfl

/-- Symmetric monoidal category structure on `HopfModuleCat k H` for triangular $\mathcal{R}$. -/
@[instance_reducible] noncomputable def symmetricCategoryOfTriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsTriangular k R] : SymmetricCategory (HopfModuleCat k H) :=
  { toBraidedCategory := braidedCategoryOfQuasitriangular R
    symmetry := fun X Y ↦ hom_ext <| LinearMap.ext fun z ↦ by
      rw [TauCeti.HopfModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.HopfModuleCat.hom_id,
        LinearMap.id_apply, braiding_hom_hom_of_quasitriangular,
        braiding_hom_hom_of_quasitriangular]
      exact quasitriangularBraiding_quasitriangularBraiding_of_isTriangular
        (R := R) (X : Type u) (Y : Type u) z }
end Quasitriangular
end HopfModuleCat

namespace FiniteHopfModuleCat
open TauCeti.FiniteHopfModuleCat
section Quasitriangular
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
/-- Braiding isomorphism $X \otimes Y \cong Y \otimes X$ in `FiniteHopfModuleCat k H`. -/
noncomputable def quasitriangularBraidingIso (R : (H ⊗[k] H)ˣ) [Bialgebra.IsQuasitriangular k R]
    (X Y : FiniteHopfModuleCat k H) : X ⊗ Y ≅ Y ⊗ X :=
  (quasitriangularBraiding R X Y).toFiniteHopfModuleCatIso

/-- Forward underlying linear map of `quasitriangularBraidingIso R X Y`. -/
@[simp] theorem quasitriangularBraidingIso_hom_hom (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : FiniteHopfModuleCat k H) :
    (quasitriangularBraidingIso R X Y).hom.hom.hom =
      (quasitriangularBraiding R X Y).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- Inverse underlying linear map of `quasitriangularBraidingIso R X Y`. -/
@[simp] theorem quasitriangularBraidingIso_inv_hom (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : FiniteHopfModuleCat k H) :
    (quasitriangularBraidingIso R X Y).inv.hom.hom =
      (quasitriangularBraiding R X Y).symm.toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_inv_hom _

/-- Braided monoidal category structure on `FiniteHopfModuleCat k H` induced by $\mathcal{R}$. -/
@[instance_reducible] noncomputable def braidedCategoryOfQuasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] : BraidedCategory (FiniteHopfModuleCat k H) :=
  let _ : BraidedCategory (HopfModuleCat k H) := HopfModuleCat.braidedCategoryOfQuasitriangular R
  ObjectProperty.fullBraidedSubcategory (TauCeti.HopfModuleCat.isFinite k H)

/-- Forward underlying linear map of the categorical braiding on `FiniteHopfModuleCat k H`. -/
@[simp] theorem braiding_hom_hom_of_quasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : FiniteHopfModuleCat k H) :
    (@BraidedCategory.braiding (FiniteHopfModuleCat k H) _ _
      (braidedCategoryOfQuasitriangular R) X Y).hom.hom.hom =
      (quasitriangularBraiding R X Y).toLinearMap := by
  let _ : BraidedCategory (HopfModuleCat k H) := HopfModuleCat.braidedCategoryOfQuasitriangular R
  exact HopfModuleCat.braiding_hom_hom_of_quasitriangular R X.obj Y.obj

/-- Inverse underlying linear map of the categorical braiding on `FiniteHopfModuleCat k H`. -/
@[simp] theorem braiding_inv_hom_of_quasitriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsQuasitriangular k R] (X Y : FiniteHopfModuleCat k H) :
    (@BraidedCategory.braiding (FiniteHopfModuleCat k H) _ _
      (braidedCategoryOfQuasitriangular R) X Y).inv.hom.hom =
      (quasitriangularBraiding R X Y).symm.toLinearMap := by
  let _ : BraidedCategory (HopfModuleCat k H) := HopfModuleCat.braidedCategoryOfQuasitriangular R
  exact HopfModuleCat.braiding_inv_hom_of_quasitriangular R X.obj Y.obj

/-- Symmetric monoidal category structure on `FiniteHopfModuleCat k H` for triangular
$\mathcal{R}$. -/
@[instance_reducible] noncomputable def symmetricCategoryOfTriangular (R : (H ⊗[k] H)ˣ)
    [Bialgebra.IsTriangular k R] : SymmetricCategory (FiniteHopfModuleCat k H) :=
  let _ : SymmetricCategory (HopfModuleCat k H) := HopfModuleCat.symmetricCategoryOfTriangular R
  ObjectProperty.fullSymmetricSubcategory (TauCeti.HopfModuleCat.isFinite k H)
end Quasitriangular
end FiniteHopfModuleCat
end PaperLib
