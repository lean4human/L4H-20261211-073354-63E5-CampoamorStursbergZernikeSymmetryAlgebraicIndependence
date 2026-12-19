import Target

open MvPolynomial

private abbrev R63 := MvPolynomial (Fin 2) ℂ
private abbrev E63 := Module.End ℂ R63

private def deg63 (s : Fin 2 →₀ ℕ) : ℕ := s 0 + s 1

private def IsHomog63 (d : ℕ) (f : R63) : Prop :=
  ∀ s : Fin 2 →₀ ℕ, f.coeff s ≠ 0 → deg63 s = d

private def GeHomog63 (d : ℕ) (f : R63) : Prop :=
  ∀ s : Fin 2 →₀ ℕ, f.coeff s ≠ 0 → d ≤ deg63 s

private lemma isHomog63_zero (d : ℕ) : IsHomog63 d 0 := by
  intro s hs
  simp at hs

private lemma isHomog63_add {d : ℕ} {f g : R63} (hf : IsHomog63 d f) (hg : IsHomog63 d g) :
    IsHomog63 d (f + g) := by
  intro s hs
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hs
  by_cases h1 : f.coeff s = 0
  · rw [h1, zero_add] at hs
    exact hg s hs
  · exact hf s h1

private lemma isHomog63_smul {d : ℕ} (c : ℂ) {f : R63} (hf : IsHomog63 d f) :
    IsHomog63 d (c • f) := by
  intro s hs
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hs
  exact hf s (right_ne_zero_of_mul hs)

private lemma isHomog63_sub {d : ℕ} {f g : R63} (hf : IsHomog63 d f) (hg : IsHomog63 d g) :
    IsHomog63 d (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact isHomog63_add hf (isHomog63_smul (-1) hg)

private lemma isHomog63_sum {ι : Type*} {d : ℕ} (S : Finset ι) (F : ι → R63)
    (hF : ∀ i ∈ S, IsHomog63 d (F i)) : IsHomog63 d (Finset.sum S F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [isHomog63_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomog63_add (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private lemma geHomog63_zero (d : ℕ) : GeHomog63 d 0 := by
  intro s hs
  simp at hs

private lemma geHomog63_add {d : ℕ} {f g : R63} (hf : GeHomog63 d f) (hg : GeHomog63 d g) :
    GeHomog63 d (f + g) := by
  intro s hs
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hs
  by_cases h1 : f.coeff s = 0
  · rw [h1, zero_add] at hs
    exact hg s hs
  · exact hf s h1

private lemma geHomog63_smul {d : ℕ} (c : ℂ) {f : R63} (hf : GeHomog63 d f) :
    GeHomog63 d (c • f) := by
  intro s hs
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hs
  exact hf s (right_ne_zero_of_mul hs)

private lemma geHomog63_sum {ι : Type*} {d : ℕ} (S : Finset ι) (F : ι → R63)
    (hF : ∀ i ∈ S, GeHomog63 d (F i)) : GeHomog63 d (Finset.sum S F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [geHomog63_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact geHomog63_add (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private lemma geHomog63_mono {d1 d2 : ℕ} {f : R63} (hle : d1 ≤ d2) (hf : GeHomog63 d2 f) :
    GeHomog63 d1 f := fun s hs => le_trans hle (hf s hs)

private lemma isHomog63_to_geHomog63 {d : ℕ} {f : R63} (hf : IsHomog63 d f) :
    GeHomog63 d f := fun s hs => le_of_eq (hf s hs).symm

private lemma eq_zero_of_isHomog_add_geHomog {d : ℕ} {g r : R63}
    (hg : IsHomog63 d g) (hr : GeHomog63 (d + 1) r) (hsum : g + r = 0) : g = 0 := by
  ext s
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hdeg : deg63 s = d
  · have hr0 : r.coeff s = 0 := by
      by_contra hne
      have := hr s hne
      omega
    have h0 : (g + r).coeff s = 0 := by
      rw [hsum]
      simp
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hr0, add_zero] at h0
    exact h0
  · by_contra hne
    exact hdeg (hg s hne)

private lemma deg63_single (i : Fin 2) : deg63 (Finsupp.single i 1) = 1 := by
  fin_cases i <;> simp [deg63]

private lemma deg63_add (s t : Fin 2 →₀ ℕ) : deg63 (s + t) = deg63 s + deg63 t := by
  simp [deg63]
  ring

private lemma coeff_p_apply (i : Fin 2) (f : R63) (s : Fin 2 →₀ ℕ) :
    (ZernikeIndependenceTarget.p i f).coeff s =
      (-Complex.I) * (f.coeff (s + Finsupp.single i 1) * ((s i : ℂ) + 1)) := by
  simp only [ZernikeIndependenceTarget.p, LinearMap.smul_apply, Derivation.coeFn_coe,
    MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_pderiv]

private lemma isHomog63_p (i : Fin 2) {d : ℕ} {f : R63} (hf : IsHomog63 (d + 1) f) :
    IsHomog63 d (ZernikeIndependenceTarget.p i f) := by
  intro s hs
  rw [coeff_p_apply] at hs
  have hne : f.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hs
    exact hs rfl
  have hdeg := hf (s + Finsupp.single i 1) hne
  rw [deg63_add, deg63_single] at hdeg
  omega

private lemma p_isHomog63_zero (i : Fin 2) {f : R63} (hf : IsHomog63 0 f) :
    ZernikeIndependenceTarget.p i f = 0 := by
  ext s
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_p_apply]
  have h0 : f.coeff (s + Finsupp.single i 1) = 0 := by
    by_contra hne
    have hdeg := hf (s + Finsupp.single i 1) hne
    rw [deg63_add, deg63_single] at hdeg
    omega
  rw [h0, zero_mul, mul_zero]

private lemma geHomog63_p (i : Fin 2) {d : ℕ} {f : R63} (hf : GeHomog63 (d + 1) f) :
    GeHomog63 d (ZernikeIndependenceTarget.p i f) := by
  intro s hs
  rw [coeff_p_apply] at hs
  have hne : f.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hs
    exact hs rfl
  have hdeg := hf (s + Finsupp.single i 1) hne
  rw [deg63_add, deg63_single] at hdeg
  omega

private lemma isHomog63_q (i : Fin 2) {d : ℕ} {f : R63} (hf : IsHomog63 d f) :
    IsHomog63 (d + 1) (ZernikeIndependenceTarget.q i f) := by
  intro s hs
  change (X i * f).coeff s ≠ 0 at hs
  rw [MvPolynomial.coeff_X_mul'] at hs
  split_ifs at hs with hmem
  · have hle : Finsupp.single i 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
    have hdeg := hf (s - Finsupp.single i 1) hs
    have hs_eq : s - Finsupp.single i 1 + Finsupp.single i 1 = s := tsub_add_cancel_of_le hle
    have hsum : deg63 s = deg63 (s - Finsupp.single i 1) + 1 := by
      conv_lhs => rw [← hs_eq]
      rw [deg63_add, deg63_single]
    omega
  · exact absurd rfl hs

private lemma geHomog63_q (i : Fin 2) {d : ℕ} {f : R63} (hf : GeHomog63 d f) :
    GeHomog63 (d + 1) (ZernikeIndependenceTarget.q i f) := by
  intro s hs
  change (X i * f).coeff s ≠ 0 at hs
  rw [MvPolynomial.coeff_X_mul'] at hs
  split_ifs at hs with hmem
  · have hle : Finsupp.single i 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
    have hdeg := hf (s - Finsupp.single i 1) hs
    have hs_eq : s - Finsupp.single i 1 + Finsupp.single i 1 = s := tsub_add_cancel_of_le hle
    have hsum : deg63 s = deg63 (s - Finsupp.single i 1) + 1 := by
      conv_lhs => rw [← hs_eq]
      rw [deg63_add, deg63_single]
    omega
  · exact absurd rfl hs

private lemma isHomog63_p_pow (i : Fin 2) (k : ℕ) {d : ℕ} {f : R63} (hf : IsHomog63 (d + k) f) :
    IsHomog63 d ((ZernikeIndependenceTarget.p i ^ k) f) := by
  induction k generalizing d f with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hdeg : d + (k + 1) = (d + k) + 1 := by omega
    rw [hdeg] at hf
    exact ih (isHomog63_p i hf)

private lemma p_pow_eq_zero_of_lt (i : Fin 2) (k : ℕ) {d : ℕ} {f : R63}
    (hf : IsHomog63 d f) (hlt : d < k) : (ZernikeIndependenceTarget.p i ^ k) f = 0 := by
  induction k generalizing d f with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases d with
    | zero =>
      rw [p_isHomog63_zero i hf, map_zero]
    | succ d' =>
      exact ih (isHomog63_p i hf) (by omega)

private lemma geHomog63_p_pow (i : Fin 2) (k : ℕ) {d : ℕ} {f : R63} (hf : GeHomog63 (d + k) f) :
    GeHomog63 d ((ZernikeIndependenceTarget.p i ^ k) f) := by
  induction k generalizing d f with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hdeg : d + (k + 1) = (d + k) + 1 := by omega
    rw [hdeg] at hf
    exact ih (geHomog63_p i hf)

private lemma isHomog63_q_pow (i : Fin 2) (k : ℕ) {d : ℕ} {f : R63} (hf : IsHomog63 d f) :
    IsHomog63 (d + k) ((ZernikeIndependenceTarget.q i ^ k) f) := by
  induction k generalizing d f with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h := ih (isHomog63_q i hf)
    have hdeg : d + 1 + k = d + (k + 1) := by omega
    rwa [hdeg] at h

private lemma geHomog63_q_pow (i : Fin 2) (k : ℕ) {d : ℕ} {f : R63} (hf : GeHomog63 d f) :
    GeHomog63 (d + k) ((ZernikeIndependenceTarget.q i ^ k) f) := by
  induction k generalizing d f with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h := ih (geHomog63_q i hf)
    have hdeg : d + 1 + k = d + (k + 1) := by omega
    rwa [hdeg] at h

private def Preserves63 (A : E63) : Prop :=
  (∀ d f, IsHomog63 d f → IsHomog63 d (A f)) ∧
  (∀ d f, GeHomog63 d f → GeHomog63 d (A f))

private lemma preserves63_zero : Preserves63 0 :=
  ⟨fun d _ _ => by simpa using isHomog63_zero d, fun d _ _ => by simpa using geHomog63_zero d⟩

private lemma preserves63_add {A B : E63} (hA : Preserves63 A) (hB : Preserves63 B) :
    Preserves63 (A + B) :=
  ⟨fun d f hf => isHomog63_add (hA.1 d f hf) (hB.1 d f hf),
   fun d f hf => geHomog63_add (hA.2 d f hf) (hB.2 d f hf)⟩

private lemma preserves63_smul (c : ℂ) {A : E63} (hA : Preserves63 A) : Preserves63 (c • A) :=
  ⟨fun d f hf => isHomog63_smul c (hA.1 d f hf),
   fun d f hf => geHomog63_smul c (hA.2 d f hf)⟩

private lemma preserves63_sub {A B : E63} (hA : Preserves63 A) (hB : Preserves63 B) :
    Preserves63 (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B]
  exact preserves63_add hA (preserves63_smul (-1) hB)

private lemma preserves63_mul {A B : E63} (hA : Preserves63 A) (hB : Preserves63 B) :
    Preserves63 (A * B) :=
  ⟨fun d f hf => hA.1 d _ (hB.1 d f hf),
   fun d f hf => hA.2 d _ (hB.2 d f hf)⟩

private lemma preserves63_pow {A : E63} (hA : Preserves63 A) (k : ℕ) : Preserves63 (A ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ hf => hf, fun _ _ hf => hf⟩
  | succ k ih =>
    rw [pow_succ]
    exact preserves63_mul ih hA

private lemma preserves63_sum {ι : Type*} (S : Finset ι) (F : ι → E63)
    (hF : ∀ i ∈ S, Preserves63 (F i)) : Preserves63 (Finset.sum S F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using preserves63_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact preserves63_add (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private lemma preserves63_qp (i j : Fin 2) :
    Preserves63 (ZernikeIndependenceTarget.q i * ZernikeIndependenceTarget.p j) := by
  constructor
  · intro d f hf
    rw [Module.End.mul_apply]
    cases d with
    | zero =>
      rw [p_isHomog63_zero j hf, map_zero]
      exact isHomog63_zero 0
    | succ d' =>
      exact isHomog63_q i (isHomog63_p j hf)
  · intro d f hf
    rw [Module.End.mul_apply]
    cases d with
    | zero =>
      intro s _
      exact Nat.zero_le _
    | succ d' =>
      exact geHomog63_q i (geHomog63_p j hf)

private lemma preserves63_dot : Preserves63 ZernikeIndependenceTarget.dot :=
  preserves63_add (preserves63_qp 0 0) (preserves63_qp 1 1)

private lemma preserves63_ang : Preserves63 ZernikeIndependenceTarget.angularMomentum :=
  preserves63_sub (preserves63_qp 0 1) (preserves63_qp 1 0)

private lemma preserves63_monomial {a b c d : ℕ} (hab : a + b = c + d) :
    Preserves63 (ZernikeIndependenceTarget.monomial a b c d) := by
  constructor
  · intro k f hf
    simp only [ZernikeIndependenceTarget.monomial, Module.End.mul_apply]
    by_cases hlt : k < d
    · rw [p_pow_eq_zero_of_lt 1 d hf hlt, map_zero, map_zero, map_zero]
      exact isHomog63_zero k
    · have hd : k = (k - d) + d := by omega
      have h1 : IsHomog63 (k - d) ((ZernikeIndependenceTarget.p 1 ^ d) f) :=
        isHomog63_p_pow 1 d (by rwa [← hd])
      by_cases hlt2 : k - d < c
      · rw [p_pow_eq_zero_of_lt 0 c h1 hlt2, map_zero, map_zero]
        exact isHomog63_zero k
      · have hc : k - d = (k - d - c) + c := by omega
        have h2 : IsHomog63 (k - d - c)
            ((ZernikeIndependenceTarget.p 0 ^ c) ((ZernikeIndependenceTarget.p 1 ^ d) f)) :=
          isHomog63_p_pow 0 c (by rwa [← hc])
        have h3 := isHomog63_q_pow 1 b h2
        have h4 := isHomog63_q_pow 0 a h3
        have hdeg : k - d - c + b + a = k := by omega
        rwa [hdeg] at h4
  · intro k f hf
    simp only [ZernikeIndependenceTarget.monomial, Module.End.mul_apply]
    by_cases hlt : k < c + d
    · have h0 : GeHomog63 0 ((ZernikeIndependenceTarget.p 0 ^ c) ((ZernikeIndependenceTarget.p 1 ^ d) f)) :=
        fun _ _ => Nat.zero_le _
      have h1 := geHomog63_q_pow 1 b h0
      have h2 := geHomog63_q_pow 0 a h1
      exact geHomog63_mono (by omega) h2
    · have h1 : GeHomog63 (k - d) ((ZernikeIndependenceTarget.p 1 ^ d) f) :=
        geHomog63_p_pow 1 d (geHomog63_mono (by omega) hf)
      have h2 : GeHomog63 (k - d - c)
          ((ZernikeIndependenceTarget.p 0 ^ c) ((ZernikeIndependenceTarget.p 1 ^ d) f)) :=
        geHomog63_p_pow 0 c (geHomog63_mono (by omega) h1)
      have h3 := geHomog63_q_pow 1 b h2
      have h4 := geHomog63_q_pow 0 a h3
      exact geHomog63_mono (by omega) h4

private lemma preserves63_corrections {N : ℕ} {A : E63}
    (hA : A ∈ ZernikeIndependenceTarget.corrections N) : Preserves63 A := by
  refine Submodule.span_induction ?_ preserves63_zero
    (fun _ _ _ _ hx hy => preserves63_add hx hy)
    (fun c _ _ hx => preserves63_smul c hx) hA
  rintro _ ⟨a, b, c, d, hab, _, _, rfl⟩
  exact preserves63_monomial hab

private def ShiftsNegTwo63 (L : E63) : Prop :=
  (∀ d f, IsHomog63 (d + 2) f → IsHomog63 d (L f)) ∧
  (∀ d f, GeHomog63 (d + 2) f → GeHomog63 d (L f))

private lemma shiftsNegTwo63_p_sq (i : Fin 2) :
    ShiftsNegTwo63 (ZernikeIndependenceTarget.p i ^ 2) :=
  ⟨fun _ _ hf => isHomog63_p_pow i 2 hf,
   fun _ _ hf => geHomog63_p_pow i 2 hf⟩

private lemma shiftsNegTwo63_add {A B : E63} (hA : ShiftsNegTwo63 A) (hB : ShiftsNegTwo63 B) :
    ShiftsNegTwo63 (A + B) :=
  ⟨fun d f hf => isHomog63_add (hA.1 d f hf) (hB.1 d f hf),
   fun d f hf => geHomog63_add (hA.2 d f hf) (hB.2 d f hf)⟩

private noncomputable def Hlead63 : E63 :=
  ZernikeIndependenceTarget.p 0 ^ 2 + ZernikeIndependenceTarget.p 1 ^ 2

private lemma shiftsNegTwo63_Hlead : ShiftsNegTwo63 Hlead63 :=
  shiftsNegTwo63_add (shiftsNegTwo63_p_sq 0) (shiftsNegTwo63_p_sq 1)

private lemma shiftsNegTwo63_pow {L : E63} (hL : ShiftsNegTwo63 L) (k : ℕ) :
    (∀ d f, IsHomog63 (d + 2 * k) f → IsHomog63 d ((L ^ k) f)) ∧
    (∀ d f, GeHomog63 (d + 2 * k) f → GeHomog63 d ((L ^ k) f)) := by
  induction k with
  | zero => exact ⟨fun _ _ hf => by simpa using hf, fun _ _ hf => by simpa using hf⟩
  | succ k ih =>
    constructor
    · intro d f hf
      rw [pow_succ, Module.End.mul_apply]
      have hdeg : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
      rw [hdeg] at hf
      exact ih.1 d _ (hL.1 (d + 2 * k) f hf)
    · intro d f hf
      rw [pow_succ, Module.End.mul_apply]
      have hdeg : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
      rw [hdeg] at hf
      exact ih.2 d _ (hL.2 (d + 2 * k) f hf)

private lemma geHomog63_add_op_pow {L B : E63} (hL : ShiftsNegTwo63 L) (hB : Preserves63 B)
    (k : ℕ) {d : ℕ} {f : R63} (hf : GeHomog63 (d + 2 * k) f) :
    GeHomog63 d (((L + B) ^ k) f) := by
  induction k generalizing d f with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h1 : GeHomog63 (d + 2 * k) ((L + B) f) := by
      change GeHomog63 (d + 2 * k) (L f + B f)
      apply geHomog63_add
      · have hdeg : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
        exact hL.2 (d + 2 * k) f (by rwa [← hdeg])
      · exact geHomog63_mono (by omega) (hB.2 (d + 2 * (k + 1)) f hf)
    exact ih h1

private lemma leading_pow_sub {L B : E63} (hL : ShiftsNegTwo63 L) (hB : Preserves63 B)
    (k : ℕ) {d : ℕ} {f : R63} (hf : IsHomog63 (d + 2 * k) f) :
    GeHomog63 (d + 1) (((L + B) ^ k) f - (L ^ k) f) := by
  induction k generalizing d f with
  | zero => simpa using geHomog63_zero (d + 1)
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    have hdeg : d + 2 * (k + 1) = (d + 2 * k) + 2 := by omega
    have hLf : IsHomog63 (d + 2 * k) (L f) :=
      hL.1 (d + 2 * k) f (by rwa [← hdeg])
    have hBf : GeHomog63 (d + 1 + 2 * k) (B f) :=
      geHomog63_mono (by omega) (isHomog63_to_geHomog63 (hB.1 (d + 2 * (k + 1)) f hf))
    have hsplit : ((L + B) ^ k) ((L + B) f) - (L ^ k) (L f) =
        (((L + B) ^ k) (L f) - (L ^ k) (L f)) + ((L + B) ^ k) (B f) := by
      change ((L + B) ^ k) (L f + B f) - (L ^ k) (L f) = _
      rw [map_add]
      abel
    rw [hsplit]
    exact geHomog63_add (ih hLf) (geHomog63_add_op_pow hL hB k hBf)

private lemma leading_monomial_sub {L1 B1 L2 B2 C : E63}
    (hL1 : ShiftsNegTwo63 L1) (hB1 : Preserves63 B1)
    (hL2 : ShiftsNegTwo63 L2) (hB2 : Preserves63 B2)
    (hC : Preserves63 C)
    (a b c : ℕ) {d : ℕ} {f : R63} (hf : IsHomog63 (d + 2 * (a + c)) f) :
    GeHomog63 (d + 1)
      ((((L1 + B1) ^ a * C ^ b * (L2 + B2) ^ c) f) - ((L1 ^ a * C ^ b * L2 ^ c) f)) := by
  have hdeg1 : d + 2 * (a + c) = (d + 2 * a) + 2 * c := by omega
  have h1 : GeHomog63 (d + 2 * a + 1) (((L2 + B2) ^ c) f - (L2 ^ c) f) :=
    leading_pow_sub hL2 hB2 c (by rwa [← hdeg1])
  have h2 : GeHomog63 (d + 2 * a + 1)
      ((C ^ b) (((L2 + B2) ^ c) f - (L2 ^ c) f)) :=
    (preserves63_pow hC b).2 (d + 2 * a + 1) _ h1
  have hdeg2 : d + 2 * a + 1 = (d + 1) + 2 * a := by omega
  have h3 : GeHomog63 (d + 1)
      (((L1 + B1) ^ a) ((C ^ b) (((L2 + B2) ^ c) f - (L2 ^ c) f))) :=
    geHomog63_add_op_pow hL1 hB1 a (by rwa [← hdeg2])
  have hL2f : IsHomog63 (d + 2 * a) ((L2 ^ c) f) :=
    (shiftsNegTwo63_pow hL2 c).1 (d + 2 * a) f (by rwa [← hdeg1])
  have hCL2f : IsHomog63 (d + 2 * a) ((C ^ b) ((L2 ^ c) f)) :=
    (preserves63_pow hC b).1 (d + 2 * a) _ hL2f
  have h4 : GeHomog63 (d + 1)
      (((L1 + B1) ^ a) ((C ^ b) ((L2 ^ c) f)) - (L1 ^ a) ((C ^ b) ((L2 ^ c) f))) :=
    leading_pow_sub hL1 hB1 a hCL2f
  have hsum :
      (((L1 + B1) ^ a * C ^ b * (L2 + B2) ^ c) f) - ((L1 ^ a * C ^ b * L2 ^ c) f) =
      (((L1 + B1) ^ a) ((C ^ b) (((L2 + B2) ^ c) f - (L2 ^ c) f))) +
      (((L1 + B1) ^ a) ((C ^ b) ((L2 ^ c) f)) - (L1 ^ a) ((C ^ b) ((L2 ^ c) f))) := by
    simp only [Module.End.mul_apply, map_sub]
    abel
  rw [hsum]
  exact geHomog63_add h3 h4

private lemma geHomog63_monomial_lt {L1 B1 L2 B2 C : E63}
    (hL1 : ShiftsNegTwo63 L1) (hB1 : Preserves63 B1)
    (hL2 : ShiftsNegTwo63 L2) (hB2 : Preserves63 B2)
    (hC : Preserves63 C)
    (a b c M : ℕ) (hlt : a + c < M) {d : ℕ} {f : R63} (hf : IsHomog63 (d + 2 * M) f) :
    GeHomog63 (d + 1) (((L1 + B1) ^ a * C ^ b * (L2 + B2) ^ c) f) := by
  simp only [Module.End.mul_apply]
  have hf_ge : GeHomog63 ((d + 1 + 2 * a) + 2 * c) f :=
    geHomog63_mono (by omega) (isHomog63_to_geHomog63 hf)
  have h1 := geHomog63_add_op_pow hL2 hB2 c hf_ge
  have h2 := (preserves63_pow hC b).2 (d + 1 + 2 * a) _ h1
  exact geHomog63_add_op_pow hL1 hB1 a h2

private noncomputable def z63 : R63 := X 0 + Complex.I • X 1
private noncomputable def w63 : R63 := X 0 - Complex.I • X 1

private lemma isHomog63_X (i : Fin 2) : IsHomog63 1 (X i : R63) := by
  intro s hs
  rw [MvPolynomial.coeff_X] at hs
  split_ifs at hs with heq
  · rw [← heq, deg63_single]
  · exact absurd rfl hs

private lemma isHomog63_mul {d1 d2 : ℕ} {f g : R63}
    (hf : IsHomog63 d1 f) (hg : IsHomog63 d2 g) : IsHomog63 (d1 + d2) (f * g) := by
  intro s hs
  rw [MvPolynomial.coeff_mul] at hs
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have ha := hf a (left_ne_zero_of_mul hne)
  have hb := hg b (right_ne_zero_of_mul hne)
  rw [← hab, deg63_add, ha, hb]

private lemma isHomog63_pow {d : ℕ} {f : R63} (hf : IsHomog63 d f) (k : ℕ) :
    IsHomog63 (k * d) (f ^ k) := by
  induction k with
  | zero =>
    intro s hs
    simp only [pow_zero, MvPolynomial.coeff_one] at hs
    split_ifs at hs with h0
    · subst h0
      simp [deg63]
    · exact absurd rfl hs
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomog63_mul ih hf

private lemma isHomog63_z : IsHomog63 1 z63 :=
  isHomog63_add (isHomog63_X 0) (isHomog63_smul Complex.I (isHomog63_X 1))

private lemma isHomog63_w : IsHomog63 1 w63 :=
  isHomog63_sub (isHomog63_X 0) (isHomog63_smul Complex.I (isHomog63_X 1))

private lemma pderiv_lin_pow (i : Fin 2) (c : ℂ) (L : R63) (hL : MvPolynomial.pderiv i L = MvPolynomial.C c)
    (k : ℕ) : MvPolynomial.pderiv i (L ^ k) = ((k : ℂ) * c) • (L ^ (k - 1)) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Derivation.leibniz_pow, hL, smul_eq_mul, nsmul_eq_mul,
      MvPolynomial.smul_eq_C_mul, map_mul, map_natCast, map_add, map_one]
    ring

private lemma p_lin_pow (i : Fin 2) (c : ℂ) (L : R63) (hL : MvPolynomial.pderiv i L = MvPolynomial.C c)
    (k : ℕ) :
    ZernikeIndependenceTarget.p i (L ^ k) = ((-Complex.I) * (k : ℂ) * c) • (L ^ (k - 1)) := by
  simp only [ZernikeIndependenceTarget.p, LinearMap.smul_apply, Derivation.coeFn_coe,
    pderiv_lin_pow i c L hL k, smul_smul]
  ring_nf

private lemma descFactorial_add_two (k m : ℕ) :
    (k + 2 * (m + 1)).descFactorial (2 * (m + 1)) =
      (k + 2 * m + 2) * (k + 2 * m + 1) * (k + 2 * m).descFactorial (2 * m) := by
  have h1 : k + 2 * (m + 1) = (k + 2 * m + 1) + 1 := by omega
  have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, h2, Nat.succ_descFactorial_succ]
  have h3 : k + 2 * m + 1 = (k + 2 * m) + 1 := by omega
  rw [h3, Nat.succ_descFactorial_succ]
  ring

private lemma p_sq_pow_lin_pow (i : Fin 2) (c : ℂ) (L : R63)
    (hL : MvPolynomial.pderiv i L = MvPolynomial.C c) (m k : ℕ) :
    ((ZernikeIndependenceTarget.p i ^ 2) ^ m) (L ^ (k + 2 * m)) =
      (((k + 2 * m).descFactorial (2 * m) : ℂ) * ((-c ^ 2) ^ m)) • (L ^ k) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hstep : (ZernikeIndependenceTarget.p i ^ 2) (L ^ (k + 2 * (m + 1))) =
        ((((k + 2 * m + 2) * (k + 2 * m + 1) : ℕ) : ℂ) * (-c ^ 2)) • (L ^ (k + 2 * m)) := by
      rw [pow_two, Module.End.mul_apply, p_lin_pow i c L hL, map_smul, p_lin_pow i c L hL, smul_smul]
      have hsub1 : k + 2 * (m + 1) - 1 = k + 2 * m + 1 := by omega
      have hsub2 : k + 2 * m + 1 - 1 = k + 2 * m := by omega
      rw [hsub1, hsub2]
      congr 1
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [hstep, map_smul, ih k, smul_smul]
    congr 1
    rw [descFactorial_add_two]
    push_cast
    ring

private lemma C_I_sq : (MvPolynomial.C Complex.I : R63) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private lemma ang_z : ZernikeIndependenceTarget.angularMomentum z63 = z63 := by
  simp only [ZernikeIndependenceTarget.angularMomentum, ZernikeIndependenceTarget.q,
    ZernikeIndependenceTarget.p, z63, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    map_add, map_smul, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C_mul, mul_zero, smul_zero, zero_sub, sub_zero,
    MvPolynomial.smul_eq_C_mul, map_neg]
  ring_nf
  rw [C_I_sq]
  try ring

private lemma ang_w : ZernikeIndependenceTarget.angularMomentum w63 = -w63 := by
  simp only [ZernikeIndependenceTarget.angularMomentum, ZernikeIndependenceTarget.q,
    ZernikeIndependenceTarget.p, w63, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    map_sub, map_smul, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C_mul, mul_zero, smul_zero, zero_sub, sub_zero,
    MvPolynomial.smul_eq_C_mul, map_neg]
  ring_nf
  rw [C_I_sq]
  try ring

private lemma ang_mul (f g : R63) :
    ZernikeIndependenceTarget.angularMomentum (f * g) =
      f * ZernikeIndependenceTarget.angularMomentum g +
        ZernikeIndependenceTarget.angularMomentum f * g := by
  simp only [ZernikeIndependenceTarget.angularMomentum, ZernikeIndependenceTarget.q,
    ZernikeIndependenceTarget.p, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
  ring

private lemma ang_zw_pow (r s : ℕ) :
    ZernikeIndependenceTarget.angularMomentum (z63 ^ r * w63 ^ s) =
      ((r : ℂ) - (s : ℂ)) • (z63 ^ r * w63 ^ s) := by
  have hz : ∀ n : ℕ, ZernikeIndependenceTarget.angularMomentum (z63 ^ n) = (n : ℂ) • z63 ^ n := by
    intro n
    induction n with
    | zero =>
      simp [ZernikeIndependenceTarget.angularMomentum, ZernikeIndependenceTarget.p]
    | succ n ih =>
      rw [pow_succ, ang_mul, ang_z, ih, smul_mul_assoc, ← pow_succ,
        Nat.cast_succ, add_smul, one_smul, add_comm]
  have hw : ∀ n : ℕ, ZernikeIndependenceTarget.angularMomentum (w63 ^ n) = (-(n : ℂ)) • w63 ^ n := by
    intro n
    induction n with
    | zero =>
      simp [ZernikeIndependenceTarget.angularMomentum, ZernikeIndependenceTarget.p]
    | succ n ih =>
      rw [pow_succ, ang_mul, ang_w, ih, mul_neg, smul_mul_assoc, ← pow_succ]
      simp [Nat.cast_succ, neg_add, add_smul, add_comm]
  rw [ang_mul, hz r, hw s, mul_smul_comm, smul_mul_assoc, ← add_smul]
  congr 1
  ring

private lemma ang_pow_zw_pow (b r s : ℕ) :
    (ZernikeIndependenceTarget.angularMomentum ^ b) (z63 ^ r * w63 ^ s) =
      (((r : ℂ) - (s : ℂ)) ^ b) • (z63 ^ r * w63 ^ s) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Module.End.mul_apply, ang_zw_pow, map_smul, ih, smul_smul]
    ring_nf

private lemma Hlead_zw_pow (r s : ℕ) :
    Hlead63 (z63 ^ r * w63 ^ s) =
      ((-4 : ℂ) * (r : ℂ) * (s : ℂ)) • (z63 ^ (r - 1) * w63 ^ (s - 1)) := by
  have hp0z : MvPolynomial.pderiv (0 : Fin 2) z63 = MvPolynomial.C 1 := by
    simp [z63, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hp0w : MvPolynomial.pderiv (0 : Fin 2) w63 = MvPolynomial.C 1 := by
    simp [w63, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hp1z : MvPolynomial.pderiv (1 : Fin 2) z63 = MvPolynomial.C Complex.I := by
    simp [z63, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.smul_eq_C_mul]
  have hp1w : MvPolynomial.pderiv (1 : Fin 2) w63 = MvPolynomial.C (-Complex.I) := by
    simp [w63, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), MvPolynomial.smul_eq_C_mul]
  have hp0 : ∀ a b : ℕ, ZernikeIndependenceTarget.p 0 (z63 ^ a * w63 ^ b) =
      ((-Complex.I) * (a : ℂ)) • (z63 ^ (a - 1) * w63 ^ b) +
      ((-Complex.I) * (b : ℂ)) • (z63 ^ a * w63 ^ (b - 1)) := by
    intro a b
    simp only [ZernikeIndependenceTarget.p, LinearMap.smul_apply, Derivation.coeFn_coe,
      Derivation.leibniz, pderiv_lin_pow 0 1 z63 hp0z, pderiv_lin_pow 0 1 w63 hp0w,
      smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_neg, map_one]
    ring
  have hp1 : ∀ a b : ℕ, ZernikeIndependenceTarget.p 1 (z63 ^ a * w63 ^ b) =
      (a : ℂ) • (z63 ^ (a - 1) * w63 ^ b) +
      (-(b : ℂ)) • (z63 ^ a * w63 ^ (b - 1)) := by
    intro a b
    simp only [ZernikeIndependenceTarget.p, LinearMap.smul_apply, Derivation.coeFn_coe,
      Derivation.leibniz, pderiv_lin_pow 1 Complex.I z63 hp1z,
      pderiv_lin_pow 1 (-Complex.I) w63 hp1w,
      smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_neg]
    ring_nf
    simp [← map_pow, Complex.I_sq]
  simp only [Hlead63, LinearMap.add_apply, pow_two, Module.End.mul_apply]
  rw [hp0 r s, hp1 r s, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    hp0 (r - 1) s, hp0 r (s - 1), hp1 (r - 1) s, hp1 r (s - 1)]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_neg, map_ofNat]
  ring_nf
  rw [C_I_sq]
  try ring

private lemma Hlead_pow_zw_pow_zero_of_lt (a r s : ℕ) (h : r < a ∨ s < a) :
    (Hlead63 ^ a) (z63 ^ r * w63 ^ s) = 0 := by
  induction a generalizing r s with
  | zero => omega
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, Hlead_zw_pow, map_smul]
    cases r with
    | zero => simp
    | succ r' =>
      cases s with
      | zero => simp
      | succ s' =>
        simp only [Nat.add_sub_cancel]
        rw [ih r' s' (by omega), smul_zero]

private lemma Hlead_pow_zw_pow (a r s : ℕ) :
    (Hlead63 ^ a) (z63 ^ (r + a) * w63 ^ (s + a)) =
      ((-4 : ℂ) ^ a * (((r + a).descFactorial a : ℕ) : ℂ) *
        (((s + a).descFactorial a : ℕ) : ℂ)) • (z63 ^ r * w63 ^ s) := by
  induction a generalizing r s with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, Hlead_zw_pow, map_smul]
    have hr : r + (a + 1) - 1 = r + a := by omega
    have hs : s + (a + 1) - 1 = s + a := by omega
    rw [hr, hs, ih r s, smul_smul]
    congr 1
    have hdr : (r + (a + 1)).descFactorial (a + 1) = (r + a + 1) * (r + a).descFactorial a := by
      have : r + (a + 1) = (r + a) + 1 := by omega
      rw [this, Nat.succ_descFactorial_succ]
    have hds : (s + (a + 1)).descFactorial (a + 1) = (s + a + 1) * (s + a).descFactorial a := by
      have : s + (a + 1) = (s + a) + 1 := by omega
      rw [this, Nat.succ_descFactorial_succ]
    rw [hdr, hds]
    push_cast
    ring

private noncomputable def eval63 : R63 →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (1 / 2 : ℂ) else -Complex.I / 2)

private lemma eval63_z : eval63 z63 = 1 := by
  simp only [eval63, z63, map_add, map_smul, MvPolynomial.aeval_X, smul_eq_mul,
    ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma eval63_w : eval63 w63 = 0 := by
  simp only [eval63, w63, map_sub, map_smul, MvPolynomial.aeval_X, smul_eq_mul,
    ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring_nf
  simp [Complex.I_sq]

private lemma eval63_zw_pow (r s : ℕ) : eval63 (z63 ^ r * w63 ^ s) = if s = 0 then 1 else 0 := by
  rw [map_mul, map_pow, map_pow, eval63_z, eval63_w, one_pow]
  cases s with
  | zero => simp
  | succ s => simp [zero_pow]

private lemma descFactorial_mul_fac (n k : ℕ) (h : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    calc
      (n - k) * n.descFactorial k * (n - (k + 1)).factorial
        = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
      _ = n.descFactorial k * (n - k).factorial := by
          conv_rhs => rw [hsub, Nat.factorial_succ]
          rw [← hsub]
      _ = n.factorial := ih (by omega)

private lemma factorial_comb_identity (a c m : ℕ) :
    (2 * (a + c) + m).descFactorial (2 * c) *
      (2 * a + m).choose (a + m) *
      (a + m).descFactorial a *
      a.descFactorial a =
    (2 * (a + c) + m).descFactorial (2 * (a + c)) := by
  have h1 : (2 * (a + c) + m).descFactorial (2 * c) * (2 * a + m).factorial =
      (2 * (a + c) + m).factorial := by
    have := descFactorial_mul_fac (2 * (a + c) + m) (2 * c) (by omega)
    have hsub : 2 * (a + c) + m - 2 * c = 2 * a + m := by omega
    rwa [hsub] at this
  have h2 : (2 * a + m).choose (a + m) * (a + m).factorial * a.factorial = (2 * a + m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a + m ≤ 2 * a + m by omega)
    have hsub : 2 * a + m - (a + m) = a := by omega
    rwa [hsub] at this
  have h3 : (a + m).descFactorial a * m.factorial = (a + m).factorial := by
    have := descFactorial_mul_fac (a + m) a (by omega)
    have hsub : a + m - a = m := by omega
    rwa [hsub] at this
  have h4 : a.descFactorial a = a.factorial := Nat.descFactorial_self a
  have h5 : (2 * (a + c) + m).descFactorial (2 * (a + c)) * m.factorial =
      (2 * (a + c) + m).factorial := by
    have := descFactorial_mul_fac (2 * (a + c) + m) (2 * (a + c)) (by omega)
    have hsub : 2 * (a + c) + m - 2 * (a + c) = m := by omega
    rwa [hsub] at this
  have hpos : 0 < (2 * a + m).factorial * (a + m).factorial * a.factorial * m.factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (2 * (a + c) + m).descFactorial (2 * c) * (2 * a + m).choose (a + m) *
        (a + m).descFactorial a * a.descFactorial a *
        ((2 * a + m).factorial * (a + m).factorial * a.factorial * m.factorial)
      = ((2 * (a + c) + m).descFactorial (2 * c) * (2 * a + m).factorial) *
        ((2 * a + m).choose (a + m) * (a + m).factorial * a.factorial) *
        ((a + m).descFactorial a * m.factorial) * a.descFactorial a := by ring
    _ = (2 * (a + c) + m).factorial * (2 * a + m).factorial * (a + m).factorial * a.factorial := by
        rw [h1, h2, h3, h4]
    _ = (2 * (a + c) + m).descFactorial (2 * (a + c)) * m.factorial *
        (2 * a + m).factorial * (a + m).factorial * a.factorial := by rw [← h5]
    _ = (2 * (a + c) + m).descFactorial (2 * (a + c)) *
        ((2 * a + m).factorial * (a + m).factorial * a.factorial * m.factorial) := by ring

private lemma eval_leading_monomial (i : Fin 2) (u : ℂ) (a b c m : ℕ) :
    let L : R63 := u • z63 + w63
    let τ : ℂ := if i = 0 then -((u + 1) ^ 2) else (u - 1) ^ 2
    eval63 ((Hlead63 ^ a * ZernikeIndependenceTarget.angularMomentum ^ b *
      (ZernikeIndependenceTarget.p i ^ 2) ^ c) (L ^ (2 * (a + c) + m))) =
      (((2 * (a + c) + m).descFactorial (2 * (a + c)) : ℕ) : ℂ) *
        u ^ m * (m : ℂ) ^ b * ((-4 : ℂ) * u) ^ a * τ ^ c := by
  intro L τ
  have hderiv : MvPolynomial.pderiv i L = MvPolynomial.C (if i = 0 then u + 1 else Complex.I * (u - 1)) := by
    fin_cases i
    · change MvPolynomial.pderiv (0 : Fin 2) (u • (X 0 + Complex.I • X 1) + (X 0 - Complex.I • X 1)) =
        MvPolynomial.C (u + 1)
      simp only [MvPolynomial.smul_eq_C_mul, map_add, map_sub, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_zero, add_zero, sub_zero, mul_one, map_one]
    · change MvPolynomial.pderiv (1 : Fin 2) (u • (X 0 + Complex.I • X 1) + (X 0 - Complex.I • X 1)) =
        MvPolynomial.C (Complex.I * (u - 1))
      simp only [MvPolynomial.smul_eq_C_mul, map_add, map_sub, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, zero_add, zero_sub, mul_one, map_mul, map_one]
      ring
  have hτ : -((if i = 0 then u + 1 else Complex.I * (u - 1)) ^ 2) = τ := by
    fin_cases i
    · rfl
    · change -((Complex.I * (u - 1)) ^ 2) = (u - 1) ^ 2
      rw [mul_pow, Complex.I_sq]
      ring
  simp only [Module.End.mul_apply]
  have hdeg : 2 * (a + c) + m = (2 * a + m) + 2 * c := by omega
  rw [hdeg, p_sq_pow_lin_pow i _ L hderiv c (2 * a + m), hτ, map_smul, map_smul, map_smul,
    smul_eq_mul]
  have hexp : L ^ (2 * a + m) =
      Finset.sum (Finset.range (2 * a + m + 1)) (fun r =>
        (((2 * a + m).choose r : ℂ) * u ^ r) • (z63 ^ r * w63 ^ (2 * a + m - r))) := by
    change (u • z63 + w63) ^ (2 * a + m) = _
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_pow, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]
    ring
  rw [hexp, map_sum, map_sum, map_sum]
  have hterm : ∀ r ∈ Finset.range (2 * a + m + 1),
      eval63 ((Hlead63 ^ a) ((ZernikeIndependenceTarget.angularMomentum ^ b)
        ((((2 * a + m).choose r : ℂ) * u ^ r) • (z63 ^ r * w63 ^ (2 * a + m - r))))) =
      if r = a + m then
        ((2 * a + m).choose (a + m) : ℂ) * u ^ (a + m) * (m : ℂ) ^ b *
          ((-4 : ℂ) ^ a * (((a + m).descFactorial a : ℕ) : ℂ) * ((a.descFactorial a : ℕ) : ℂ))
      else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [map_smul, map_smul, map_smul, smul_eq_mul, ang_pow_zw_pow, map_smul, map_smul, smul_eq_mul]
    by_cases hlt : r < a ∨ 2 * a + m - r < a
    · rw [Hlead_pow_zw_pow_zero_of_lt a r (2 * a + m - r) hlt, map_zero, mul_zero, mul_zero]
      have hne : r ≠ a + m := by omega
      simp [hne]
    · push_neg at hlt
      have hr_eq : r = (r - a) + a := by omega
      have hs_eq : 2 * a + m - r = (a + m - r) + a := by omega
      have hzw : z63 ^ r * w63 ^ (2 * a + m - r) = z63 ^ ((r - a) + a) * w63 ^ ((a + m - r) + a) := by
        rw [← hr_eq, ← hs_eq]
      rw [hzw, Hlead_pow_zw_pow, map_smul, smul_eq_mul, eval63_zw_pow]
      by_cases hreq : r = a + m
      · subst hreq
        have h0 : a + m - (a + m) = 0 := by omega
        have h1 : a + m - a = m := by omega
        have h2 : 2 * a + m - (a + m) = a := by omega
        simp only [h0, ↓reduceIte, mul_one, h1, h2]
        have hdiff : ((a + m : ℕ) : ℂ) - (a : ℂ) = (m : ℂ) := by push_cast; ring
        rw [hdiff]
        have h3 : m + a = a + m := by omega
        have h4 : 0 + a = a := by omega
        rw [h3, h4]
        ring
      · have hne0 : a + m - r ≠ 0 := by omega
        simp [hne0, hreq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (2 * a + m + 1)) (a + m)]
  have hmem : a + m ∈ Finset.range (2 * a + m + 1) := by
    rw [Finset.mem_range]
    omega
  simp only [hmem, ↓reduceIte]
  rw [← hdeg]
  have hcomb := congrArg (fun n : ℕ => (n : ℂ)) (factorial_comb_identity a c m)
  push_cast at hcomb
  calc
    (((2 * (a + c) + m).descFactorial (2 * c) : ℕ) : ℂ) * τ ^ c *
        (((2 * a + m).choose (a + m) : ℂ) * u ^ (a + m) * (m : ℂ) ^ b *
          ((-4 : ℂ) ^ a * (((a + m).descFactorial a : ℕ) : ℂ) * ((a.descFactorial a : ℕ) : ℂ)))
      = ((((2 * (a + c) + m).descFactorial (2 * c) : ℕ) : ℂ) * ((2 * a + m).choose (a + m) : ℂ) *
          (((a + m).descFactorial a : ℕ) : ℂ) * ((a.descFactorial a : ℕ) : ℂ)) *
          u ^ m * (m : ℂ) ^ b * ((-4 : ℂ) * u) ^ a * τ ^ c := by
        rw [pow_add, mul_pow]
        ring
    _ = (((2 * (a + c) + m).descFactorial (2 * (a + c)) : ℕ) : ℂ) *
          u ^ m * (m : ℂ) ^ b * ((-4 : ℂ) * u) ^ a * τ ^ c := by
        rw [hcomb]

private lemma poly_coeff_zero_of_nat_roots (S : Finset ℕ) (g : ℕ → ℂ)
    (hg : ∀ m : ℕ, Finset.sum S (fun b => g b * (m : ℂ) ^ b) = 0) :
    ∀ b ∈ S, g b = 0 := by
  let P : Polynomial ℂ := Finset.sum S (fun b => Polynomial.C (g b) * Polynomial.X ^ b)
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot P
    refine Set.Infinite.mono (s := Set.range (fun m : ℕ => (m : ℂ))) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨m, rfl⟩
    change Polynomial.IsRoot P (m : ℂ)
    rw [Polynomial.IsRoot]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hg m
  intro b hb
  have hcoeff : P.coeff b = 0 := by rw [hP0, Polynomial.coeff_zero]
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single b] at hcoeff
  · simpa using hcoeff
  · intro b' _ hne
    simp [hne.symm]
  · intro hnot
    exact absurd hb hnot

private lemma poly_leading_basis_zero (i : Fin 2) (M : ℕ) (c : ℕ → ℂ)
    (hc : ∀ u : ℂ, u ≠ 0 →
      Finset.sum (Finset.range (M + 1)) (fun a =>
        c a * ((-4 : ℂ) * u) ^ a * (if i = 0 then -((u + 1) ^ 2) else (u - 1) ^ 2) ^ (M - a)) = 0) :
    ∀ a ≤ M, c a = 0 := by
  let qPoly : Polynomial ℂ :=
    if i = 0 then -((Polynomial.X + 1) ^ 2) else (Polynomial.X - 1) ^ 2
  let P : Polynomial ℂ :=
    Finset.sum (Finset.range (M + 1)) (fun a =>
      Polynomial.C (c a) * (Polynomial.C (-4 : ℂ) * Polynomial.X) ^ a * qPoly ^ (M - a))
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot P
    refine Set.Infinite.mono (s := Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ))) ?_
      (Set.infinite_range_of_injective (fun m n h => by
        have := Nat.cast_injective (R := ℂ) h
        omega))
    rintro _ ⟨n, rfl⟩
    change Polynomial.IsRoot P ((n + 1 : ℕ) : ℂ)
    rw [Polynomial.IsRoot]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hq : qPoly.eval ((n + 1 : ℕ) : ℂ) =
        if i = 0 then -((((n + 1 : ℕ) : ℂ) + 1) ^ 2) else (((n + 1 : ℕ) : ℂ) - 1) ^ 2 := by
      fin_cases i <;> simp [qPoly]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hq]
    exact hc ((n + 1 : ℕ) : ℂ) hne
  have hq0 : qPoly.eval 0 ≠ 0 := by
    fin_cases i <;> simp [qPoly]
  have hstrong : ∀ k ≤ M, (∀ j < k, c j = 0) → c k = 0 := by
    intro k hk hprev
    have hfactor : P = Polynomial.X ^ k *
        Finset.sum (Finset.range (M + 1)) (fun a =>
          if k ≤ a then
            Polynomial.C (c a * (-4 : ℂ) ^ a) * Polynomial.X ^ (a - k) * qPoly ^ (M - a)
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hka : k ≤ a
      · simp only [hka, ↓reduceIte]
        have h4 : (Polynomial.C (-4 : ℂ) * Polynomial.X) ^ a =
            Polynomial.C ((-4 : ℂ) ^ a) * Polynomial.X ^ a := by
          rw [mul_pow, Polynomial.C_pow]
        rw [h4]
        have hpow : (Polynomial.X : Polynomial ℂ) ^ k * Polynomial.X ^ (a - k) = Polynomial.X ^ a := by
          rw [← pow_add, Nat.add_sub_of_le hka]
        calc
          Polynomial.C (c a) * (Polynomial.C ((-4 : ℂ) ^ a) * Polynomial.X ^ a) * qPoly ^ (M - a)
            = Polynomial.C (c a * (-4 : ℂ) ^ a) * Polynomial.X ^ a * qPoly ^ (M - a) := by
              rw [Polynomial.C_mul]; ring
          _ = Polynomial.X ^ k *
              (Polynomial.C (c a * (-4 : ℂ) ^ a) * Polynomial.X ^ (a - k) * qPoly ^ (M - a)) := by
              rw [← hpow]; ring
      · have hlt : a < k := by omega
        simp only [hka, ↓reduceIte, mul_zero, hprev a hlt, map_zero, zero_mul]
    have hXne : (Polynomial.X : Polynomial ℂ) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
    rw [hP0] at hfactor
    have hsum0 : Finset.sum (Finset.range (M + 1)) (fun a =>
        if k ≤ a then
          Polynomial.C (c a * (-4 : ℂ) ^ a) * Polynomial.X ^ (a - k) * qPoly ^ (M - a)
        else 0) = 0 := (mul_eq_zero.mp hfactor.symm).resolve_left hXne
    have hev := congrArg (Polynomial.eval 0) hsum0
    simp only [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hev
    rw [Finset.sum_eq_single k] at hev
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hev
      have h4ne : (-4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hqne : (qPoly.eval 0) ^ (M - k) ≠ 0 := pow_ne_zero (M - k) hq0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_right hqne)).resolve_right h4ne
    · intro a _ hne
      by_cases hka : k ≤ a
      · have hpos : a - k ≠ 0 := by omega
        simp [hka, zero_pow hpos]
      · simp [hka]
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  intro a ha
  induction a using Nat.strong_induction_on with
  | h k ih => exact hstrong k ha (fun j hj => ih j hj (by omega))

private lemma orderedIndependent_of_correction {N : ℕ} {γ : ℕ → ℂ} (i : Fin 2) {T : E63}
    (hT : T - ZernikeIndependenceTarget.p i ^ 2 ∈ ZernikeIndependenceTarget.corrections N) :
    ZernikeIndependenceTarget.OrderedIndependent
      (ZernikeIndependenceTarget.hamiltonian N γ)
      ZernikeIndependenceTarget.angularMomentum T := by
  classical
  let H := ZernikeIndependenceTarget.hamiltonian N γ
  let C := ZernikeIndependenceTarget.angularMomentum
  let B1 : E63 := Finset.sum (Finset.Icc 1 N) (fun k => γ k • ZernikeIndependenceTarget.dot ^ k)
  let B2 : E63 := T - ZernikeIndependenceTarget.p i ^ 2
  have hH : H = Hlead63 + B1 := by
    simp only [H, Hlead63, B1, ZernikeIndependenceTarget.hamiltonian]
  have hT_eq : T = ZernikeIndependenceTarget.p i ^ 2 + B2 := by
    simp only [B2, add_sub_cancel]
  have hB1 : Preserves63 B1 :=
    preserves63_sum _ _ (fun k _ => preserves63_smul (γ k) (preserves63_pow preserves63_dot k))
  have hB2 : Preserves63 B2 := preserves63_corrections hT
  have hL1 : ShiftsNegTwo63 Hlead63 := shiftsNegTwo63_Hlead
  have hL2 : ShiftsNegTwo63 (ZernikeIndependenceTarget.p i ^ 2) := shiftsNegTwo63_p_sq i
  rw [ZernikeIndependenceTarget.OrderedIndependent, linearIndependent_iff']
  intro S lam hlin
  by_contra hne_all
  push Not at hne_all
  let S' := S.filter (fun e => lam e ≠ 0)
  have hS'_ne : S'.Nonempty := by
    obtain ⟨e, heS, hne⟩ := hne_all
    exact ⟨e, Finset.mem_filter.mpr ⟨heS, hne⟩⟩
  let M : ℕ := (S'.image (fun e => e.1 + e.2.2)).max' (hS'_ne.image _)
  have hM_le : ∀ e ∈ S', e.1 + e.2.2 ≤ M := fun e he =>
    Finset.le_max' (S'.image (fun e => e.1 + e.2.2)) _ (Finset.mem_image_of_mem (fun e => e.1 + e.2.2) he)
  have hM_mem : ∃ e ∈ S', e.1 + e.2.2 = M := by
    obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp
      (Finset.max'_mem (S'.image (fun e => e.1 + e.2.2)) (hS'_ne.image (fun e => e.1 + e.2.2)))
    exact ⟨e, he, hEq⟩
  let S_top := S'.filter (fun e => e.1 + e.2.2 = M)
  have hsum_S' : Finset.sum S' (fun e => lam e • (H ^ e.1 * C ^ e.2.1 * T ^ e.2.2)) = 0 := by
    have hlin' : Finset.sum S (fun e => lam e • (H ^ e.1 * C ^ e.2.1 * T ^ e.2.2)) = 0 := hlin
    rw [← hlin']
    apply Finset.sum_subset (Finset.filter_subset _ S)
    intro e heS hnot
    have h0 : lam e = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨heS, hne⟩)
    simp [h0]
  have hlead_zero : ∀ m : ℕ, ∀ f : R63, IsHomog63 (m + 2 * M) f →
      Finset.sum S_top (fun e =>
        lam e • ((Hlead63 ^ e.1 * C ^ e.2.1 * (ZernikeIndependenceTarget.p i ^ 2) ^ e.2.2) f)) = 0 := by
    intro m f hf
    have htot : Finset.sum S' (fun e =>
        lam e • ((H ^ e.1 * C ^ e.2.1 * T ^ e.2.2) f)) = 0 := by
      have := congrArg (fun A : E63 => A f) hsum_S'
      simpa [LinearMap.sum_apply, LinearMap.smul_apply] using this
    let g : R63 := Finset.sum S_top (fun e =>
      lam e • ((Hlead63 ^ e.1 * C ^ e.2.1 * (ZernikeIndependenceTarget.p i ^ 2) ^ e.2.2) f))
    let r1 : R63 := Finset.sum S_top (fun e =>
      lam e • (((H ^ e.1 * C ^ e.2.1 * T ^ e.2.2) f) -
        ((Hlead63 ^ e.1 * C ^ e.2.1 * (ZernikeIndependenceTarget.p i ^ 2) ^ e.2.2) f)))
    let r2 : R63 := Finset.sum (S'.filter (fun e => e.1 + e.2.2 ≠ M)) (fun e =>
      lam e • ((H ^ e.1 * C ^ e.2.1 * T ^ e.2.2) f))
    have hg : IsHomog63 m g := by
      apply isHomog63_sum
      intro e he
      have hdeg : e.1 + e.2.2 = M := (Finset.mem_filter.mp he).2
      apply isHomog63_smul
      simp only [Module.End.mul_apply]
      have hf1 : IsHomog63 ((m + 2 * e.1) + 2 * e.2.2) f := by
        have : (m + 2 * e.1) + 2 * e.2.2 = m + 2 * M := by omega
        rwa [this]
      have h1 := (shiftsNegTwo63_pow hL2 e.2.2).1 (m + 2 * e.1) f hf1
      have h2 := (preserves63_pow preserves63_ang e.2.1).1 (m + 2 * e.1) _ h1
      exact (shiftsNegTwo63_pow hL1 e.1).1 m _ h2
    have hr1 : GeHomog63 (m + 1) r1 := by
      apply geHomog63_sum
      intro e he
      have hdeg : e.1 + e.2.2 = M := (Finset.mem_filter.mp he).2
      apply geHomog63_smul
      rw [hH, hT_eq]
      exact leading_monomial_sub hL1 hB1 hL2 hB2 preserves63_ang e.1 e.2.1 e.2.2 (by rwa [hdeg])
    have hr2 : GeHomog63 (m + 1) r2 := by
      apply geHomog63_sum
      intro e he
      have heS' := (Finset.mem_filter.mp he).1
      have hneM := (Finset.mem_filter.mp he).2
      have hlt : e.1 + e.2.2 < M := lt_of_le_of_ne (hM_le e heS') hneM
      apply geHomog63_smul
      rw [hH, hT_eq]
      exact geHomog63_monomial_lt hL1 hB1 hL2 hB2 preserves63_ang e.1 e.2.1 e.2.2 M hlt hf
    have hsum_eq : g + (r1 + r2) = 0 := by
      have hgr1 : g + r1 = Finset.sum S_top (fun e =>
          lam e • ((H ^ e.1 * C ^ e.2.1 * T ^ e.2.2) f)) := by
        simp only [g, r1, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        rw [← smul_add, add_sub_cancel]
      rw [← add_assoc, hgr1]
      have hpart := Finset.sum_filter_add_sum_filter_not S' (fun e => e.1 + e.2.2 = M)
        (fun e => lam e • ((H ^ e.1 * C ^ e.2.1 * T ^ e.2.2) f))
      simpa only [S_top, r2, ne_eq, htot] using hpart
    exact eq_zero_of_isHomog_add_geHomog hg (geHomog63_add hr1 hr2) hsum_eq
  have heval_zero : ∀ m : ℕ, ∀ u : ℂ, u ≠ 0 →
      Finset.sum S_top (fun e =>
        lam e * (m : ℂ) ^ e.2.1 * ((-4 : ℂ) * u) ^ e.1 *
          (if i = 0 then -((u + 1) ^ 2) else (u - 1) ^ 2) ^ (M - e.1)) = 0 := by
    intro m u hu
    let L : R63 := u • z63 + w63
    have hLhom : IsHomog63 1 L := isHomog63_add (isHomog63_smul u isHomog63_z) isHomog63_w
    have hfhom : IsHomog63 (m + 2 * M) (L ^ (2 * M + m)) := by
      have := isHomog63_pow hLhom (2 * M + m)
      have hdeg : (2 * M + m) * 1 = m + 2 * M := by omega
      rwa [hdeg] at this
    have h0 := congrArg eval63 (hlead_zero m (L ^ (2 * M + m)) hfhom)
    rw [map_zero, map_sum] at h0
    have hrew : Finset.sum S_top (fun e =>
        eval63 (lam e • ((Hlead63 ^ e.1 * C ^ e.2.1 *
          (ZernikeIndependenceTarget.p i ^ 2) ^ e.2.2) (L ^ (2 * M + m))))) =
        ((((2 * M + m).descFactorial (2 * M) : ℕ) : ℂ) * u ^ m) *
        Finset.sum S_top (fun e =>
          lam e * (m : ℂ) ^ e.2.1 * ((-4 : ℂ) * u) ^ e.1 *
            (if i = 0 then -((u + 1) ^ 2) else (u - 1) ^ 2) ^ (M - e.1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      have hdeg : e.1 + e.2.2 = M := (Finset.mem_filter.mp he).2
      have hc_eq : e.2.2 = M - e.1 := by omega
      rw [map_smul, smul_eq_mul]
      have hev := eval_leading_monomial i u e.1 e.2.1 e.2.2 m
      rw [hdeg] at hev
      change lam e * eval63 ((Hlead63 ^ e.1 * C ^ e.2.1 *
        (ZernikeIndependenceTarget.p i ^ 2) ^ e.2.2) (L ^ (2 * M + m))) = _
      rw [hev, hc_eq]
      ring
    rw [hrew] at h0
    have hfac_pos : 0 < (2 * M + m).descFactorial (2 * M) :=
      Nat.descFactorial_pos.mpr (by omega)
    have hfac_ne : ((((2 * M + m).descFactorial (2 * M) : ℕ) : ℂ) * u ^ m) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfac_pos)) (pow_ne_zero m hu)
    exact (mul_eq_zero.mp h0).resolve_left hfac_ne
  obtain ⟨e0, he0S', he0M⟩ := hM_mem
  have hba_zero : ∀ m : ℕ, ∀ a ≤ M,
      Finset.sum (S_top.filter (fun e => e.1 = a)) (fun e => lam e * (m : ℂ) ^ e.2.1) = 0 := by
    intro m
    apply poly_leading_basis_zero i M
    intro u hu
    have hsum := heval_zero m u hu
    rw [← hsum]
    have hpart : Finset.sum (Finset.range (M + 1)) (fun a =>
        (Finset.sum (S_top.filter (fun e => e.1 = a)) (fun e => lam e * (m : ℂ) ^ e.2.1)) *
          ((-4 : ℂ) * u) ^ a * (if i = 0 then -((u + 1) ^ 2) else (u - 1) ^ 2) ^ (M - a)) =
        Finset.sum (Finset.range (M + 1)) (fun a =>
          Finset.sum (S_top.filter (fun e => e.1 = a)) (fun e =>
            lam e * (m : ℂ) ^ e.2.1 * ((-4 : ℂ) * u) ^ e.1 *
              (if i = 0 then -((u + 1) ^ 2) else (u - 1) ^ 2) ^ (M - e.1))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
    rw [hpart]
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro e he
    rw [Finset.mem_range]
    have hdeg := (Finset.mem_filter.mp he).2
    omega
  let a0 := e0.1
  let c0 := e0.2.2
  have ha0 : a0 ≤ M := by omega
  let Bset : Finset ℕ := (S_top.filter (fun e => e.1 = a0)).image (fun e => e.2.1)
  have hBzero : ∀ b ∈ Bset, lam (a0, b, c0) = 0 := by
    apply poly_coeff_zero_of_nat_roots Bset (fun b => lam (a0, b, c0))
    intro m
    have h0 := hba_zero m a0 ha0
    rw [← h0]
    symm
    refine Finset.sum_nbij (fun e => e.2.1) ?_ ?_ ?_ ?_
    · intro e he
      exact Finset.mem_image_of_mem _ he
    · intro e1 he1 e2 he2 hbe
      have h1a : e1.1 = a0 := (Finset.mem_filter.mp he1).2
      have h2a : e2.1 = a0 := (Finset.mem_filter.mp he2).2
      have h1M : e1.1 + e1.2.2 = M := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
      have h2M : e2.1 + e2.2.2 = M := (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
      ext
      · exact h1a.trans h2a.symm
      · exact hbe
      · omega
    · intro b hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨e, he, rfl⟩
    · intro e he
      have hea : e.1 = a0 := (Finset.mem_filter.mp he).2
      have heM : e.1 + e.2.2 = M := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hec : e.2.2 = c0 := by omega
      have heq : e = (a0, e.2.1, c0) := by
        rcases e with ⟨ea, eb, ec⟩
        simp only at hea hec
        rw [hea, hec]
      rw [← heq]
  have he0_in : e0.2.1 ∈ Bset :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he0S', he0M⟩, rfl⟩)
  have hzero := hBzero e0.2.1 he0_in
  have he0_eq : (a0, e0.2.1, c0) = e0 := rfl
  rw [he0_eq] at hzero
  exact (Finset.mem_filter.mp he0S').2 hzero

theorem wishpool_solution : wishpool_target_prop := by
  intro N _ γ _ T U hT hU
  exact ⟨orderedIndependent_of_correction 1 hT.1, orderedIndependent_of_correction 0 hU.1⟩
