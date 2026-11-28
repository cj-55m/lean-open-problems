import FormalConjectures.OEIS.«92243»
namespace FrontierAttempt
open OeisA92243 (a)

/-- Walker over odd candidates `m, m+2, …` (`f` of them). State: index `k` of the last prime, the
last prime `p`, last gap `g`, number of ups `u` and downs `d`. Primality test: `gcd m P = 1`. -/
def walk (P : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, k, p, g, u, d => (k, p, g, u, d)
  | f+1, m, k, p, g, u, d =>
    if Nat.gcd m P == 1 then
      walk P f (m+2) (k+1) m (m-p) (if g < m-p then u+1 else u) (if m-p < g then d+1 else d)
    else walk P f (m+2) k p g u d

/-- Invariant: all numbers `< m` processed; `m` odd. -/
def Inv (m : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  Odd m ∧ 1 ≤ s.1 ∧ Nat.nth Nat.Prime s.1 = s.2.1 ∧ Nat.count Nat.Prime m = s.1 + 1 ∧
  OeisA92243.primeGap s.1 = s.2.2.1 ∧
  ∑ j ∈ Finset.Icc 2 s.1, ((OeisA92243.primeGap j : ℤ) - (OeisA92243.primeGap (j - 1) : ℤ)).sign
    = (s.2.2.2.1 : ℤ) - (s.2.2.2.2 : ℤ)

theorem sign_sub (g g' : ℕ) :
    ((g' : ℤ) - (g : ℤ)).sign =
      (((if g < g' then 1 else 0 : ℕ) : ℤ) - ((if g' < g then 1 else 0 : ℕ) : ℤ)) := by
  rcases lt_trichotomy g g' with h | h | h
  · have h' : ¬ g' < g := by omega
    rw [if_pos h, if_neg h', Int.sign_eq_one_of_pos (by omega)]; simp
  · subst h; simp
  · have h' : ¬ g < g' := by omega
    rw [if_neg h', if_pos h, Int.sign_eq_neg_one_of_neg (by omega)]; simp

theorem walk_inv (P lo hi : ℕ) (hlo : 3 ≤ lo)
    (hP : ∀ m, lo ≤ m → m < hi → (Nat.gcd m P = 1 ↔ m.Prime)) :
    ∀ f m k p g u d, lo ≤ m → m + 2 * f ≤ hi + 1 → Inv m (k, p, g, u, d) →
      Inv (m + 2 * f) (walk P f m k p g u d) := by
  intro f
  induction f with
  | zero => intro m k p g u d _ _ h; simpa [walk] using h
  | succ f ih =>
    intro m k p g u d hm hhi h
    obtain ⟨hodd, hk, hnth, hcnt, hgap, hsum⟩ := h
    simp only at hk hnth hcnt hgap hsum
    have hodd2 : Odd (m + 2) := by
      obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    have hnp : ¬ (m + 1).Prime := by
      intro hpr
      obtain ⟨t, ht⟩ := hodd
      have h2 : (2 : ℕ) ∣ m + 1 := ⟨t + 1, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2
      omega
    have hc2 : Nat.count Nat.Prime (m + 2) = Nat.count Nat.Prime m + if m.Prime then 1 else 0 := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.count_succ, Nat.count_succ, if_neg hnp]
      rfl
    have key : Inv (m + 2) (if Nat.gcd m P == 1 then
        (k+1, m, m-p, (if g < m-p then u+1 else u), (if m-p < g then d+1 else d))
        else (k, p, g, u, d)) := by
      by_cases hpr : m.Prime
      · have ht : (Nat.gcd m P == 1) = true := by
          rw [beq_iff_eq]; exact (hP m hm (by omega)).mpr hpr
        rw [if_pos ht]
        have hn1 : Nat.nth Nat.Prime (k + 1) = m := by
          rw [← hcnt]; exact Nat.nth_count hpr
        have hg1 : OeisA92243.primeGap (k + 1) = m - p := by
          unfold OeisA92243.primeGap; rw [hn1, Nat.add_sub_cancel, hnth]
        refine ⟨hodd2, by simp, hn1, ?_, hg1, ?_⟩
        · simp only; rw [hc2, if_pos hpr, hcnt]
        · simp only
          rw [Finset.sum_Icc_succ_top (by omega), hsum, hg1, Nat.add_sub_cancel, hgap,
            sign_sub]
          split_ifs <;> push_cast <;> ring
      · have ht : ¬ (Nat.gcd m P == 1) = true := by
          rw [beq_iff_eq]; exact fun h => hpr ((hP m hm (by omega)).mp h)
        rw [if_neg ht]
        refine ⟨hodd2, hk, hnth, ?_, hgap, hsum⟩
        simp only; rw [hc2, if_neg hpr, hcnt]
    have e : m + 2 * (f + 1) = (m + 2) + 2 * f := by ring
    rw [e]
    unfold walk
    by_cases ht : (Nat.gcd m P == 1) = true
    · rw [if_pos ht] at key ⊢
      exact ih _ _ _ _ _ _ (by omega) (by omega) key
    · rw [if_neg ht] at key ⊢
      exact ih _ _ _ _ _ _ (by omega) (by omega) key

theorem test_fact (n m : ℕ) (h1 : n < m) (h2 : m < (n + 1) * (n + 1)) :
    Nat.gcd m (Nat.factorial n) = 1 ↔ m.Prime := by
  have hm1 : m ≠ 1 := by
    rintro rfl
    have : n = 0 := by omega
    subst this; omega
  change Nat.Coprime m (Nat.factorial n) ↔ _
  rw [Nat.coprime_factorial_iff hm1]
  constructor
  · intro h
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have : (n + 1) * (n + 1) ≤ m.minFac ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul h h
    omega
  · intro h; rw [h.minFac_eq]; exact h1

theorem init_inv : Inv 5 (1, 3, 1, 0, 0) := by
  refine ⟨by decide, le_refl _, Nat.nth_prime_one_eq_three, by decide, ?_, by simp⟩
  unfold OeisA92243.primeGap
  simp [Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]

theorem final (m k p g u d : ℕ) (h : Inv m (k, p, g, u, d)) (hk : 250000 < k) (hu : d < u) :
    ∃ n > 250000, a n > 0 := by
  refine ⟨k, hk, ?_⟩
  unfold a
  have hs := h.2.2.2.2.2
  simp only at hs
  rw [if_neg (by omega), hs]
  omega


def PA : ℕ := 0x6

theorem PA_eq : PA = Nat.factorial 3 := by decide +kernel

theorem PA_test : ∀ m, 4 ≤ m → m < 16 → (Nat.gcd m PA = 1 ↔ m.Prime) := by
  intro m h1 h2
  rw [PA_eq]
  exact test_fact 3 m (by omega) (by omega)

theorem c1 : walk PA 6 5 1 3 1 0 0 = (5, 13, 2, 2, 1) := by decide +kernel

theorem i1 : Inv 17 (5, 13, 2, 2, 1) := by
  have h := walk_inv PA 4 16 (by decide) PA_test 6 5 1 3 1 0 0 (by decide) (by decide) init_inv
  rw [c1] at h
  exact h

def PB : ℕ := 0x13077775800

theorem PB_eq : PB = Nat.factorial 15 := by decide +kernel

theorem PB_test : ∀ m, 16 ≤ m → m < 256 → (Nat.gcd m PB = 1 ↔ m.Prime) := by
  intro m h1 h2
  rw [PB_eq]
  exact test_fact 15 m (by omega) (by omega)

theorem c2 : walk PB 120 17 5 13 2 2 1 = (53, 251, 10, 25, 22) := by decide +kernel

theorem i2 : Inv 257 (53, 251, 10, 25, 22) := by
  have h := walk_inv PB 16 256 (by decide) PB_test 120 17 5 13 2 2 1 (by decide) (by decide) i1
  rw [c2] at h
  exact h

def PC : ℕ := 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e4580000000000000000000000000000000000000000000000000000000000000

theorem PC_eq : PC = Nat.factorial 255 := by decide +kernel

theorem PC_test : ∀ m, 256 ≤ m → m < 65536 → (Nat.gcd m PC = 1 ↔ m.Prime) := by
  intro m h1 h2
  rw [PC_eq]
  exact test_fact 255 m (by omega) (by omega)

theorem c3 : walk PC 16000 257 53 251 10 25 22 = (3458, 32251, 14, 1657, 1618) := by decide +kernel

theorem i3 : Inv 32257 (3458, 32251, 14, 1657, 1618) := by
  have h := walk_inv PC 256 65536 (by decide) PC_test 16000 257 53 251 10 25 22 (by decide) (by decide) i2
  rw [c3] at h
  exact h

theorem c4 : walk PC 16000 32257 3458 32251 14 1657 1618 = (6433, 64237, 6, 3083, 3043) := by decide +kernel

theorem i4 : Inv 64257 (6433, 64237, 6, 3083, 3043) := by
  have h := walk_inv PC 256 65536 (by decide) PC_test 16000 32257 3458 32251 14 1657 1618 (by decide) (by decide) i3
  rw [c4] at h
  exact h

theorem c5 : walk PC 640 64257 6433 64237 6 3083 3043 = (6541, 65521, 2, 3135, 3097) := by decide +kernel

theorem i5 : Inv 65537 (6541, 65521, 2, 3135, 3097) := by
  have h := walk_inv PC 256 65536 (by decide) PC_test 640 64257 6433 64237 6 3083 3043 (by decide) (by decide) i4
  rw [c5] at h
  exact h

def PD : ℕ := 0x8bdbeecc54356f36b43d242a729d95ef52dd701bc64c7c8fc87ac50ec3ff51f740650be2cb51d0196deae64743537af03923faf1f0d9daf85c3f0df2c4f2179be64071feb5fd423f24c8526be056c175e79bd0a4156b8ba2847d7695e32bdad78158fccfaadf77bd8532d7390c8ecb0c54a23892b605f9cdccfe9ff3fbf454ee164c5632a2bf2ffa3eef5e9492fc70845c8235cfc3cbe35a82c6c45143439e61d34a80da1ad57f3686782674130c584c86d6894caf4fb732644da94d8c1c58e331e87b0bacec544ff90b43f0196a3ad4fcb1dffd26535985c545b3b836a2cb29ec944a1e32ce933fcd97808eb6c78e5d9da30e8020d9a95b21e3198d3c77def58487730d2348c6c176df0a08154ea6d624df00390c02f58f546c7c14a8bc234a4178bd2afcd0852408f07f4cfd1b9c1ebd0221cc420ee86c32be3d4662e521731128f26d2d7daac528399cb4617c8af1bbadcfe88f72a31549bb92e8decc97c3756044568c9de04a0aa97248aad5de8441a5a665cc8374ab453ae649b73e68ed25f0b273ff7a65a5454173d9f0a2e689789d25640f6d067ea99cb5ccef0999e8ace10301f89f0559b7e8a011426acac17a120df63eb16cf73219f76539875946fba00953940cfd10fb891d8dcb1191fde88a08b7101cbeb04e09938ff029224d3242ed8cb8c66598c4d8bb8b36dd4efdd04b4d494074c08f22fec11ffc7a77cd23b5023e456c225c7b6e2f5ec974cc7136e8cf2f5e33cf49e401ff1f796115aa95f286e31461a48225ac63a87141b8dd2cb2742b792f74bc42b89c52ee16d2b3058e2d1b5d919cf20801c836cb03a425ca5e5a85128299da80b2bb4b388980ce99686203562a2f21d746a0c1d44bc48a26304afc2a091f492109618476b3ec49220af8f2ef085b2c03743b4290a2edd5f395b6f1b8a03f13a50ea5c91947bd7ad194d8c72d289de977c1facf7e8123c0f96433e63c14e571f5c85097c241d5d7d0b175eff8ae5519c18245a1ba0950e38dc79733835b6e054172abc6b15cea9f099648050cdf21c34e164b0128fd57e929f9335e953702260759abdbc4236c81aa911d3e9bc2f8433c577cef7ea8e558dac5a98714fe2b03c2fccdf4ae7115c510a6558ad1ecea02b1d0b182ea05332d89fe1b87a27bfa5b5de0ee94bc331892522ca0223a1c1ac759570454edb40e0ce83285fd24b538c19d1f24449330afde8fdd21429ea650279e47ecb510e6c5d01ef7e993477c4ab31ea061c21ac67a87322fb4b048bf262383696d25b4566533ac84dc038260eac2946e197a967897874ef5fd22b0d861c7234e181aacadfae419e4ac569719e946ba0402a5f3899eccf173b64b85e8a171f48cb8858685235b94e6d922ad79ecd9b06bf277b4fbb747bf3259d82baeb94024e905e1c397451e457bdcf6dd82e32d176bf50e12211caf68ef76b8e05bf5ec6211b799508f2499ee63b498e1527a436b24ad0f4204a351fe3a09804e63d1226c308f0f11b0d6393d992ed49c3990410d6c7ccc8e8268a151ae32c89664f792eec8d4313d07e539294703449f3e43145d2b73e059abf081ac2250ee05ba60d9e5d47e9db9d28f10a0bd034552a3a2856bba9e9d36f1417491a0bdbb24e82bb746050439acb5eab40dbda0efa4ae81ba602ee0b34e9b69ef7355114efe7596085a2df61de24d13eed553e369e960d096b4c73cf2eb3884fd4f8f2600951c7f1760897d8371e113a0248e4dd27301dd192efc2da5afaa3aab65a486c27673dbc23c6a7f6fa6e079930a8654441de3c432117a7b7899f77da0159b839233ced82066fd7d9419ee2fc5cb61841c25ee3fade4c5834cab8c6c1ede553b23f267c947fedd6455d3291680bed8707dcd0944582206a679ce70d7148f92f3d3278f25a18ba6cacb264e5d4985a32f5de00806a50acb7a8699747b8c7109c26b1a4a0e50647bbba0c06e561461b22b839de9d27d29b28b62e4f1dbae50d5114cac644295bc159a94da61bd58a5145cfa7fd745c30b427e8f161edabc4dd7294f99cd41650f24bc18955cc6b3be4f1a6e8f24687844e70439a85af5156db1e08c13329ff1ecf09148ece858da1ae25b91a451475d37c5b42accf9b1cf29e5307a2c59e5da74af7ef75bf99a7aaa4dd3fa0a0d508b4bb59f4949bbaf5a7ae0c1b80f5cc6ce54d5013db0a89fcb726d9419e2a4546f14978f95a8cf485e78d50818f01d5c67bde6b7be761630d891205da3da30f5136fdf6c36743bc4fc1dcc85b3a5e6d155283b9282de4bf8857e9728ccdbb0b50b0d0f946a19a3b4df388980a8e6c8bd5ef9b1c056f5cea93bdf316a9c8f7f9eaa9bfc7654bbc1ccc12619c607e1114b7f1556794d7764f4810d9338d78439c5433f3ef78b37a18195ca6cb1f132fd94513620c025baefff1ef28f8cf2690d008ff09aa3bae461e90b9b48f44f756e19ed992e6881eb5d39a2af963f3e89641a02ff52446d0cfe59f8b2b89fd77d590b315c42155c5750f1d93cb88ff0f0da5f12425a5f8be87ea3656e65118a1260f3ed16cf9aecc8d24ccb7c91c005506c91e7e8fb4c5c5bf7754ef4ba1b7f60c100ab97d270ec64e1bac2eeab3651159aefd3476bef70e556fa8737e13308842d124241161e4c46bf14dd26fe382950346f9cb882fbec2c6662c68f82b835d5ac24ecc0725164427511bf0e089e9d24d89a75bf0aa599c10e122ad73c2d2b4a316f32af5f5e8a5d8b6d614a559b462e8564ce6f27cfcce677f987e86b4535ff90fd11f7afbc6001d8cc6992b2bb9ade75dfce72c0cffbdac7e67acf3aee6dd6f0dc34999b92a9a586336bd38606ae8b90635f06624328e189b75ce49f4c4180782e99d57ab19e6b6d04262000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem PD_eq : PD = Nat.factorial 1919 := by decide +kernel

theorem PD_test : ∀ m, 1920 ≤ m → m < 3686400 → (Nat.gcd m PD = 1 ↔ m.Prime) := by
  intro m h1 h2
  rw [PD_eq]
  exact test_fact 1919 m (by omega) (by omega)

theorem c6 : walk PD 16000 65537 6541 65521 2 3135 3097 = (9377, 97523, 12, 4504, 4442) := by decide +kernel

theorem i6 : Inv 97537 (9377, 97523, 12, 4504, 4442) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 65537 6541 65521 2 3135 3097 (by decide) (by decide) i5
  rw [c6] at h
  exact h

theorem c7 : walk PD 16000 97537 9377 97523 12 4504 4442 = (12124, 129533, 4, 5821, 5764) := by decide +kernel

theorem i7 : Inv 129537 (12124, 129533, 4, 5821, 5764) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 97537 9377 97523 12 4504 4442 (by decide) (by decide) i6
  rw [c7] at h
  exact h

theorem c8 : walk PD 16000 129537 12124 129533 4 5821 5764 = (14810, 161531, 4, 7123, 7046) := by decide +kernel

theorem i8 : Inv 161537 (14810, 161531, 4, 7123, 7046) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 129537 12124 129533 4 5821 5764 (by decide) (by decide) i7
  rw [c8] at h
  exact h

theorem c9 : walk PD 16000 161537 14810 161531 4 7123 7046 = (17456, 193513, 6, 8377, 8323) := by decide +kernel

theorem i9 : Inv 193537 (17456, 193513, 6, 8377, 8323) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 161537 14810 161531 4 7123 7046 (by decide) (by decide) i8
  rw [c9] at h
  exact h

theorem c10 : walk PD 16000 193537 17456 193513 6 8377 8323 = (20066, 225529, 2, 9631, 9589) := by decide +kernel

theorem i10 : Inv 225537 (20066, 225529, 2, 9631, 9589) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 193537 17456 193513 6 8377 8323 (by decide) (by decide) i9
  rw [c10] at h
  exact h

theorem c11 : walk PD 16000 225537 20066 225529 2 9631 9589 = (22640, 257519, 16, 10861, 10828) := by decide +kernel

theorem i11 : Inv 257537 (22640, 257519, 16, 10861, 10828) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 225537 20066 225529 2 9631 9589 (by decide) (by decide) i10
  rw [c11] at h
  exact h

theorem c12 : walk PD 16000 257537 22640 257519 16 10861 10828 = (25187, 289511, 22, 12086, 12059) := by decide +kernel

theorem i12 : Inv 289537 (25187, 289511, 22, 12086, 12059) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 257537 22640 257519 16 10861 10828 (by decide) (by decide) i11
  rw [c12] at h
  exact h

theorem c13 : walk PD 16000 289537 25187 289511 22 12086 12059 = (27729, 321509, 40, 13316, 13261) := by decide +kernel

theorem i13 : Inv 321537 (27729, 321509, 40, 13316, 13261) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 289537 25187 289511 22 12086 12059 (by decide) (by decide) i12
  rw [c13] at h
  exact h

theorem c14 : walk PD 16000 321537 27729 321509 40 13316 13261 = (30253, 353531, 4, 14513, 14490) := by decide +kernel

theorem i14 : Inv 353537 (30253, 353531, 4, 14513, 14490) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 321537 27729 321509 40 13316 13261 (by decide) (by decide) i13
  rw [c14] at h
  exact h

theorem c15 : walk PD 16000 353537 30253 353531 4 14513 14490 = (32723, 385531, 12, 15707, 15673) := by decide +kernel

theorem i15 : Inv 385537 (32723, 385531, 12, 15707, 15673) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 353537 30253 353531 4 14513 14490 (by decide) (by decide) i14
  rw [c15] at h
  exact h

theorem c16 : walk PD 16000 385537 32723 385531 12 15707 15673 = (35190, 417523, 12, 16898, 16856) := by decide +kernel

theorem i16 : Inv 417537 (35190, 417523, 12, 16898, 16856) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 385537 32723 385531 12 15707 15673 (by decide) (by decide) i15
  rw [c16] at h
  exact h

theorem c17 : walk PD 16000 417537 35190 417523 12 16898 16856 = (37667, 449473, 14, 18082, 18056) := by decide +kernel

theorem i17 : Inv 449537 (37667, 449473, 14, 18082, 18056) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 417537 35190 417523 12 16898 16856 (by decide) (by decide) i16
  rw [c17] at h
  exact h

theorem c18 : walk PD 16000 449537 37667 449473 14 18082 18056 = (40125, 481531, 18, 19266, 19250) := by decide +kernel

theorem i18 : Inv 481537 (40125, 481531, 18, 19266, 19250) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 449537 37667 449473 14 18082 18056 (by decide) (by decide) i17
  rw [c18] at h
  exact h

theorem c19 : walk PD 16000 481537 40125 481531 18 19266 19250 = (42561, 513533, 4, 20423, 20426) := by decide +kernel

theorem i19 : Inv 513537 (42561, 513533, 4, 20423, 20426) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 481537 40125 481531 18 19266 19250 (by decide) (by decide) i18
  rw [c19] at h
  exact h

theorem c20 : walk PD 16000 513537 42561 513533 4 20423 20426 = (44983, 545533, 6, 21605, 21588) := by decide +kernel

theorem i20 : Inv 545537 (44983, 545533, 6, 21605, 21588) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 513537 42561 513533 4 20423 20426 (by decide) (by decide) i19
  rw [c20] at h
  exact h

theorem c21 : walk PD 16000 545537 44983 545533 6 21605 21588 = (47400, 577531, 2, 22774, 22751) := by decide +kernel

theorem i21 : Inv 577537 (47400, 577531, 2, 22774, 22751) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 545537 44983 545533 6 21605 21588 (by decide) (by decide) i20
  rw [c21] at h
  exact h

theorem c22 : walk PD 16000 577537 47400 577531 2 22774 22751 = (49825, 609533, 6, 23953, 23896) := by decide +kernel

theorem i22 : Inv 609537 (49825, 609533, 6, 23953, 23896) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 577537 47400 577531 2 22774 22751 (by decide) (by decide) i21
  rw [c22] at h
  exact h

theorem c23 : walk PD 16000 609537 49825 609533 6 23953 23896 = (52187, 641521, 2, 25092, 25039) := by decide +kernel

theorem i23 : Inv 641537 (52187, 641521, 2, 25092, 25039) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 609537 49825 609533 6 23953 23896 (by decide) (by decide) i22
  rw [c23] at h
  exact h

theorem c24 : walk PD 16000 641537 52187 641521 2 25092 25039 = (54581, 673529, 16, 26246, 26201) := by decide +kernel

theorem i24 : Inv 673537 (54581, 673529, 16, 26246, 26201) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 641537 52187 641521 2 25092 25039 (by decide) (by decide) i23
  rw [c24] at h
  exact h

theorem c25 : walk PD 16000 673537 54581 673529 16 26246 26201 = (56967, 705533, 12, 27406, 27348) := by decide +kernel

theorem i25 : Inv 705537 (56967, 705533, 12, 27406, 27348) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 673537 54581 673529 16 26246 26201 (by decide) (by decide) i24
  rw [c25] at h
  exact h

theorem c26 : walk PD 16000 705537 56967 705533 12 27406 27348 = (59343, 737533, 2, 28547, 28495) := by decide +kernel

theorem i26 : Inv 737537 (59343, 737533, 2, 28547, 28495) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 705537 56967 705533 12 27406 27348 (by decide) (by decide) i25
  rw [c26] at h
  exact h

theorem c27 : walk PD 16000 737537 59343 737533 2 28547 28495 = (61696, 769487, 18, 29654, 29640) := by decide +kernel

theorem i27 : Inv 769537 (61696, 769487, 18, 29654, 29640) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 737537 59343 737533 2 28547 28495 (by decide) (by decide) i26
  rw [c27] at h
  exact h

theorem c28 : walk PD 16000 769537 61696 769487 18 29654 29640 = (64071, 801517, 14, 30824, 30763) := by decide +kernel

theorem i28 : Inv 801537 (64071, 801517, 14, 30824, 30763) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 769537 61696 769487 18 29654 29640 (by decide) (by decide) i27
  rw [c28] at h
  exact h

theorem c29 : walk PD 16000 801537 64071 801517 14 30824 30763 = (66432, 833509, 18, 31947, 31908) := by decide +kernel

theorem i29 : Inv 833537 (66432, 833509, 18, 31947, 31908) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 801537 64071 801517 14 30824 30763 (by decide) (by decide) i28
  rw [c29] at h
  exact h

theorem c30 : walk PD 16000 833537 66432 833509 18 31947 31908 = (68757, 865511, 12, 33063, 33018) := by decide +kernel

theorem i30 : Inv 865537 (68757, 865511, 12, 33063, 33018) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 833537 66432 833509 18 31947 31908 (by decide) (by decide) i29
  rw [c30] at h
  exact h

theorem c31 : walk PD 16000 865537 68757 865511 12 33063 33018 = (71103, 897527, 10, 34215, 34151) := by decide +kernel

theorem i31 : Inv 897537 (71103, 897527, 10, 34215, 34151) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 865537 68757 865511 12 33063 33018 (by decide) (by decide) i30
  rw [c31] at h
  exact h

theorem c32 : walk PD 16000 897537 71103 897527 10 34215 34151 = (73437, 929527, 20, 35344, 35266) := by decide +kernel

theorem i32 : Inv 929537 (73437, 929527, 20, 35344, 35266) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 897537 71103 897527 10 34215 34151 (by decide) (by decide) i31
  rw [c32] at h
  exact h

theorem c33 : walk PD 16000 929537 73437 929527 20 35344 35266 = (75730, 961531, 2, 36442, 36387) := by decide +kernel

theorem i33 : Inv 961537 (75730, 961531, 2, 36442, 36387) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 929537 73437 929527 20 35344 35266 (by decide) (by decide) i32
  rw [c33] at h
  exact h

theorem c34 : walk PD 16000 961537 75730 961531 2 36442 36387 = (78029, 993527, 34, 37562, 37491) := by decide +kernel

theorem i34 : Inv 993537 (78029, 993527, 34, 37562, 37491) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 961537 75730 961531 2 36442 36387 (by decide) (by decide) i33
  rw [c34] at h
  exact h

theorem c35 : walk PD 16000 993537 78029 993527 34 37562 37491 = (80379, 1025513, 4, 38691, 38615) := by decide +kernel

theorem i35 : Inv 1025537 (80379, 1025513, 4, 38691, 38615) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 993537 78029 993527 34 37562 37491 (by decide) (by decide) i34
  rw [c35] at h
  exact h

theorem c36 : walk PD 16000 1025537 80379 1025513 4 38691 38615 = (82652, 1057531, 38, 39793, 39714) := by decide +kernel

theorem i36 : Inv 1057537 (82652, 1057531, 38, 39793, 39714) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1025537 80379 1025513 4 38691 38615 (by decide) (by decide) i35
  rw [c36] at h
  exact h

theorem c37 : walk PD 16000 1057537 82652 1057531 38 39793 39714 = (84952, 1089523, 14, 40921, 40799) := by decide +kernel

theorem i37 : Inv 1089537 (84952, 1089523, 14, 40921, 40799) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1057537 82652 1057531 38 39793 39714 (by decide) (by decide) i36
  rw [c37] at h
  exact h

theorem c38 : walk PD 16000 1089537 84952 1089523 14 40921 40799 = (87286, 1121509, 56, 42063, 41913) := by decide +kernel

theorem i38 : Inv 1121537 (87286, 1121509, 56, 42063, 41913) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1089537 84952 1089523 14 40921 40799 (by decide) (by decide) i37
  rw [c38] at h
  exact h

theorem c39 : walk PD 16000 1121537 87286 1121509 56 42063 41913 = (89563, 1153531, 14, 43146, 43020) := by decide +kernel

theorem i39 : Inv 1153537 (89563, 1153531, 14, 43146, 43020) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1121537 87286 1121509 56 42063 41913 (by decide) (by decide) i38
  rw [c39] at h
  exact h

theorem c40 : walk PD 16000 1153537 89563 1153531 14 43146 43020 = (91897, 1185523, 12, 44268, 44147) := by decide +kernel

theorem i40 : Inv 1185537 (91897, 1185523, 12, 44268, 44147) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1153537 89563 1153531 14 43146 43020 (by decide) (by decide) i39
  rw [c40] at h
  exact h

theorem c41 : walk PD 16000 1185537 91897 1185523 12 44268 44147 = (94178, 1217533, 12, 45364, 45248) := by decide +kernel

theorem i41 : Inv 1217537 (94178, 1217533, 12, 45364, 45248) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1185537 91897 1185523 12 44268 44147 (by decide) (by decide) i40
  rw [c41] at h
  exact h

theorem c42 : walk PD 16000 1217537 94178 1217533 12 45364 45248 = (96436, 1249531, 12, 46468, 46332) := by decide +kernel

theorem i42 : Inv 1249537 (96436, 1249531, 12, 46468, 46332) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1217537 94178 1217533 12 45364 45248 (by decide) (by decide) i41
  rw [c42] at h
  exact h

theorem c43 : walk PD 16000 1249537 96436 1249531 12 46468 46332 = (98711, 1281523, 2, 47551, 47438) := by decide +kernel

theorem i43 : Inv 1281537 (98711, 1281523, 2, 47551, 47438) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1249537 96436 1249531 12 46468 46332 (by decide) (by decide) i42
  rw [c43] at h
  exact h

theorem c44 : walk PD 16000 1281537 98711 1281523 2 47551 47438 = (100977, 1313467, 14, 48658, 48526) := by decide +kernel

theorem i44 : Inv 1313537 (100977, 1313467, 14, 48658, 48526) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1281537 98711 1281523 2 47551 47438 (by decide) (by decide) i43
  rw [c44] at h
  exact h

theorem c45 : walk PD 16000 1313537 100977 1313467 14 48658 48526 = (103246, 1345507, 26, 49743, 49639) := by decide +kernel

theorem i45 : Inv 1345537 (103246, 1345507, 26, 49743, 49639) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1313537 100977 1313467 14 48658 48526 (by decide) (by decide) i44
  rw [c45] at h
  exact h

theorem c46 : walk PD 16000 1345537 103246 1345507 26 49743 49639 = (105499, 1377533, 16, 50831, 50714) := by decide +kernel

theorem i46 : Inv 1377537 (105499, 1377533, 16, 50831, 50714) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1345537 103246 1345507 26 49743 49639 (by decide) (by decide) i45
  rw [c46] at h
  exact h

theorem c47 : walk PD 16000 1377537 105499 1377533 16 50831 50714 = (107773, 1409533, 2, 51933, 51804) := by decide +kernel

theorem i47 : Inv 1409537 (107773, 1409533, 2, 51933, 51804) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1377537 105499 1377533 16 50831 50714 (by decide) (by decide) i46
  rw [c47] at h
  exact h

theorem c48 : walk PD 16000 1409537 107773 1409533 2 51933 51804 = (110034, 1441529, 6, 53028, 52902) := by decide +kernel

theorem i48 : Inv 1441537 (110034, 1441529, 6, 53028, 52902) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1409537 107773 1409533 2 51933 51804 (by decide) (by decide) i47
  rw [c48] at h
  exact h

theorem c49 : walk PD 16000 1441537 110034 1441529 6 53028 52902 = (112291, 1473533, 4, 54099, 53984) := by decide +kernel

theorem i49 : Inv 1473537 (112291, 1473533, 4, 54099, 53984) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1441537 110034 1441529 6 53028 52902 (by decide) (by decide) i48
  rw [c49] at h
  exact h

theorem c50 : walk PD 16000 1473537 112291 1473533 4 54099 53984 = (114571, 1505521, 2, 55193, 55095) := by decide +kernel

theorem i50 : Inv 1505537 (114571, 1505521, 2, 55193, 55095) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1473537 112291 1473533 4 54099 53984 (by decide) (by decide) i49
  rw [c50] at h
  exact h

theorem c51 : walk PD 16000 1505537 114571 1505521 2 55193 55095 = (116792, 1537517, 4, 56252, 56183) := by decide +kernel

theorem i51 : Inv 1537537 (116792, 1537517, 4, 56252, 56183) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1505537 114571 1505521 2 55193 55095 (by decide) (by decide) i50
  rw [c51] at h
  exact h

theorem c52 : walk PD 16000 1537537 116792 1537517 4 56252 56183 = (119027, 1569517, 30, 57325, 57266) := by decide +kernel

theorem i52 : Inv 1569537 (119027, 1569517, 30, 57325, 57266) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1537537 116792 1537517 4 56252 56183 (by decide) (by decide) i51
  rw [c52] at h
  exact h

theorem c53 : walk PD 16000 1569537 119027 1569517 30 57325 57266 = (121240, 1601533, 6, 58363, 58357) := by decide +kernel

theorem i53 : Inv 1601537 (121240, 1601533, 6, 58363, 58357) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1569537 119027 1569517 30 57325 57266 (by decide) (by decide) i52
  rw [c53] at h
  exact h

theorem c54 : walk PD 16000 1601537 121240 1601533 6 58363 58357 = (123499, 1633531, 72, 59446, 59456) := by decide +kernel

theorem i54 : Inv 1633537 (123499, 1633531, 72, 59446, 59456) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1601537 121240 1601533 6 58363 58357 (by decide) (by decide) i53
  rw [c54] at h
  exact h

theorem c55 : walk PD 16000 1633537 123499 1633531 72 59446 59456 = (125708, 1665533, 4, 60503, 60523) := by decide +kernel

theorem i55 : Inv 1665537 (125708, 1665533, 4, 60503, 60523) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1633537 123499 1633531 72 59446 59456 (by decide) (by decide) i54
  rw [c55] at h
  exact h

theorem c56 : walk PD 16000 1665537 125708 1665533 4 60503 60523 = (127958, 1697533, 14, 61603, 61598) := by decide +kernel

theorem i56 : Inv 1697537 (127958, 1697533, 14, 61603, 61598) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1665537 125708 1665533 4 60503 60523 (by decide) (by decide) i55
  rw [c56] at h
  exact h

theorem c57 : walk PD 16000 1697537 127958 1697533 14 61603 61598 = (130181, 1729523, 6, 62665, 62688) := by decide +kernel

theorem i57 : Inv 1729537 (130181, 1729523, 6, 62665, 62688) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1697537 127958 1697533 14 61603 61598 (by decide) (by decide) i56
  rw [c57] at h
  exact h

theorem c58 : walk PD 16000 1729537 130181 1729523 6 62665 62688 = (132385, 1761527, 10, 63729, 63776) := by decide +kernel

theorem i58 : Inv 1761537 (132385, 1761527, 10, 63729, 63776) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1729537 130181 1729523 6 62665 62688 (by decide) (by decide) i57
  rw [c58] at h
  exact h

theorem c59 : walk PD 16000 1761537 132385 1761527 10 63729 63776 = (134614, 1793507, 4, 64799, 64861) := by decide +kernel

theorem i59 : Inv 1793537 (134614, 1793507, 4, 64799, 64861) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1761537 132385 1761527 10 63729 63776 (by decide) (by decide) i58
  rw [c59] at h
  exact h

theorem c60 : walk PD 16000 1793537 134614 1793507 4 64799 64861 = (136849, 1825531, 14, 65887, 65942) := by decide +kernel

theorem i60 : Inv 1825537 (136849, 1825531, 14, 65887, 65942) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1793537 134614 1793507 4 64799 64861 (by decide) (by decide) i59
  rw [c60] at h
  exact h

theorem c61 : walk PD 16000 1825537 136849 1825531 14 65887 65942 = (139075, 1857533, 12, 66954, 67027) := by decide +kernel

theorem i61 : Inv 1857537 (139075, 1857533, 12, 66954, 67027) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1825537 136849 1825531 14 65887 65942 (by decide) (by decide) i60
  rw [c61] at h
  exact h

theorem c62 : walk PD 16000 1857537 139075 1857533 12 66954 67027 = (141311, 1889527, 6, 68034, 68104) := by decide +kernel

theorem i62 : Inv 1889537 (141311, 1889527, 6, 68034, 68104) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1857537 139075 1857533 12 66954 67027 (by decide) (by decide) i61
  rw [c62] at h
  exact h

theorem c63 : walk PD 16000 1889537 141311 1889527 6 68034 68104 = (143522, 1921531, 2, 69103, 69170) := by decide +kernel

theorem i63 : Inv 1921537 (143522, 1921531, 2, 69103, 69170) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1889537 141311 1889527 6 68034 68104 (by decide) (by decide) i62
  rw [c63] at h
  exact h

theorem c64 : walk PD 16000 1921537 143522 1921531 2 69103 69170 = (145742, 1953529, 12, 70156, 70255) := by decide +kernel

theorem i64 : Inv 1953537 (145742, 1953529, 12, 70156, 70255) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1921537 143522 1921531 2 69103 69170 (by decide) (by decide) i63
  rw [c64] at h
  exact h

theorem c65 : walk PD 16000 1953537 145742 1953529 12 70156 70255 = (147919, 1985513, 4, 71228, 71293) := by decide +kernel

theorem i65 : Inv 1985537 (147919, 1985513, 4, 71228, 71293) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1953537 145742 1953529 12 70156 70255 (by decide) (by decide) i64
  rw [c65] at h
  exact h

theorem c66 : walk PD 16000 1985537 147919 1985513 4 71228 71293 = (150159, 2017529, 16, 72293, 72386) := by decide +kernel

theorem i66 : Inv 2017537 (150159, 2017529, 16, 72293, 72386) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 1985537 147919 1985513 4 71228 71293 (by decide) (by decide) i65
  rw [c66] at h
  exact h

theorem c67 : walk PD 16000 2017537 150159 2017529 16 72293 72386 = (152350, 2049533, 12, 73348, 73447) := by decide +kernel

theorem i67 : Inv 2049537 (152350, 2049533, 12, 73348, 73447) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2017537 150159 2017529 16 72293 72386 (by decide) (by decide) i66
  rw [c67] at h
  exact h

theorem c68 : walk PD 16000 2049537 152350 2049533 12 73348 73447 = (154545, 2081491, 8, 74414, 74504) := by decide +kernel

theorem i68 : Inv 2081537 (154545, 2081491, 8, 74414, 74504) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2049537 152350 2049533 12 73348 73447 (by decide) (by decide) i67
  rw [c68] at h
  exact h

theorem c69 : walk PD 16000 2081537 154545 2081491 8 74414 74504 = (156741, 2113523, 10, 75453, 75593) := by decide +kernel

theorem i69 : Inv 2113537 (156741, 2113523, 10, 75453, 75593) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2081537 154545 2081491 8 74414 74504 (by decide) (by decide) i68
  rw [c69] at h
  exact h

theorem c70 : walk PD 16000 2113537 156741 2113523 10 75453 75593 = (158958, 2145529, 32, 76537, 76651) := by decide +kernel

theorem i70 : Inv 2145537 (158958, 2145529, 32, 76537, 76651) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2113537 156741 2113523 10 75453 75593 (by decide) (by decide) i69
  rw [c70] at h
  exact h

theorem c71 : walk PD 16000 2145537 158958 2145529 32 76537 76651 = (161155, 2177531, 10, 77590, 77739) := by decide +kernel

theorem i71 : Inv 2177537 (161155, 2177531, 10, 77590, 77739) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2145537 158958 2145529 32 76537 76651 (by decide) (by decide) i70
  rw [c71] at h
  exact h

theorem c72 : walk PD 16000 2177537 161155 2177531 10 77590 77739 = (163320, 2209523, 12, 78653, 78765) := by decide +kernel

theorem i72 : Inv 2209537 (163320, 2209523, 12, 78653, 78765) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2177537 161155 2177531 10 77590 77739 (by decide) (by decide) i71
  rw [c72] at h
  exact h

theorem c73 : walk PD 16000 2209537 163320 2209523 12 78653 78765 = (165508, 2241527, 4, 79695, 79838) := by decide +kernel

theorem i73 : Inv 2241537 (165508, 2241527, 4, 79695, 79838) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2209537 163320 2209523 12 78653 78765 (by decide) (by decide) i72
  rw [c73] at h
  exact h

theorem c74 : walk PD 16000 2241537 165508 2241527 4 79695 79838 = (167730, 2273533, 26, 80755, 80932) := by decide +kernel

theorem i74 : Inv 2273537 (167730, 2273533, 26, 80755, 80932) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2241537 165508 2241527 4 79695 79838 (by decide) (by decide) i73
  rw [c74] at h
  exact h

theorem c75 : walk PD 16000 2273537 167730 2273533 26 80755 80932 = (169887, 2305487, 4, 81802, 81978) := by decide +kernel

theorem i75 : Inv 2305537 (169887, 2305487, 4, 81802, 81978) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2273537 167730 2273533 26 80755 80932 (by decide) (by decide) i74
  rw [c75] at h
  exact h

theorem c76 : walk PD 16000 2305537 169887 2305487 4 81802 81978 = (172046, 2337527, 18, 82873, 82992) := by decide +kernel

theorem i76 : Inv 2337537 (172046, 2337527, 18, 82873, 82992) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2305537 169887 2305487 4 81802 81978 (by decide) (by decide) i75
  rw [c76] at h
  exact h

theorem c77 : walk PD 16000 2337537 172046 2337527 18 82873 82992 = (174221, 2369527, 8, 83914, 84055) := by decide +kernel

theorem i77 : Inv 2369537 (174221, 2369527, 8, 83914, 84055) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2337537 172046 2337527 18 82873 82992 (by decide) (by decide) i76
  rw [c77] at h
  exact h

theorem c78 : walk PD 16000 2369537 174221 2369527 8 83914 84055 = (176398, 2401517, 4, 84972, 85103) := by decide +kernel

theorem i78 : Inv 2401537 (176398, 2401517, 4, 84972, 85103) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2369537 174221 2369527 8 83914 84055 (by decide) (by decide) i77
  rw [c78] at h
  exact h

theorem c79 : walk PD 16000 2401537 176398 2401517 4 84972 85103 = (178559, 2433523, 2, 86003, 86151) := by decide +kernel

theorem i79 : Inv 2433537 (178559, 2433523, 2, 86003, 86151) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2401537 176398 2401517 4 84972 85103 (by decide) (by decide) i78
  rw [c79] at h
  exact h

theorem c80 : walk PD 16000 2433537 178559 2433523 2 86003 86151 = (180749, 2465513, 4, 87053, 87207) := by decide +kernel

theorem i80 : Inv 2465537 (180749, 2465513, 4, 87053, 87207) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2433537 178559 2433523 2 86003 86151 (by decide) (by decide) i79
  rw [c80] at h
  exact h

theorem c81 : walk PD 16000 2465537 180749 2465513 4 87053 87207 = (182900, 2497513, 2, 88074, 88274) := by decide +kernel

theorem i81 : Inv 2497537 (182900, 2497513, 2, 88074, 88274) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2465537 180749 2465513 4 87053 87207 (by decide) (by decide) i80
  rw [c81] at h
  exact h

theorem c82 : walk PD 16000 2497537 182900 2497513 2 88074 88274 = (185084, 2529533, 4, 89098, 89349) := by decide +kernel

theorem i82 : Inv 2529537 (185084, 2529533, 4, 89098, 89349) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2497537 182900 2497513 2 88074 88274 (by decide) (by decide) i81
  rw [c82] at h
  exact h

theorem c83 : walk PD 16000 2529537 185084 2529533 4 89098 89349 = (187242, 2561527, 6, 90150, 90379) := by decide +kernel

theorem i83 : Inv 2561537 (187242, 2561527, 6, 90150, 90379) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2529537 185084 2529533 4 89098 89349 (by decide) (by decide) i82
  rw [c83] at h
  exact h

theorem c84 : walk PD 16000 2561537 187242 2561527 6 90150 90379 = (189432, 2593529, 12, 91205, 91446) := by decide +kernel

theorem i84 : Inv 2593537 (189432, 2593529, 12, 91205, 91446) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2561537 187242 2561527 6 90150 90379 (by decide) (by decide) i83
  rw [c84] at h
  exact h

theorem c85 : walk PD 16000 2593537 189432 2593529 12 91205 91446 = (191589, 2625533, 10, 92225, 92515) := by decide +kernel

theorem i85 : Inv 2625537 (191589, 2625533, 10, 92225, 92515) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2593537 189432 2593529 12 91205 91446 (by decide) (by decide) i84
  rw [c85] at h
  exact h

theorem c86 : walk PD 16000 2625537 191589 2625533 10 92225 92515 = (193785, 2657533, 6, 93287, 93586) := by decide +kernel

theorem i86 : Inv 2657537 (193785, 2657533, 6, 93287, 93586) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2625537 191589 2625533 10 92225 92515 (by decide) (by decide) i85
  rw [c86] at h
  exact h

theorem c87 : walk PD 16000 2657537 193785 2657533 6 93287 93586 = (195924, 2689523, 22, 94352, 94598) := by decide +kernel

theorem i87 : Inv 2689537 (195924, 2689523, 22, 94352, 94598) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2657537 193785 2657533 6 93287 93586 (by decide) (by decide) i86
  rw [c87] at h
  exact h

theorem c88 : walk PD 16000 2689537 195924 2689523 22 94352 94598 = (198114, 2721533, 16, 95418, 95653) := by decide +kernel

theorem i88 : Inv 2721537 (198114, 2721533, 16, 95418, 95653) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2689537 195924 2689523 22 94352 94598 (by decide) (by decide) i87
  rw [c88] at h
  exact h

theorem c89 : walk PD 16000 2721537 198114 2721533 16 95418 95653 = (200233, 2753533, 32, 96448, 96676) := by decide +kernel

theorem i89 : Inv 2753537 (200233, 2753533, 32, 96448, 96676) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2721537 198114 2721533 16 95418 95653 (by decide) (by decide) i88
  rw [c89] at h
  exact h

theorem c90 : walk PD 16000 2753537 200233 2753533 32 96448 96676 = (202391, 2785513, 2, 97475, 97720) := by decide +kernel

theorem i90 : Inv 2785537 (202391, 2785513, 2, 97475, 97720) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2753537 200233 2753533 32 96448 96676 (by decide) (by decide) i89
  rw [c90] at h
  exact h

theorem c91 : walk PD 16000 2785537 202391 2785513 2 97475 97720 = (204576, 2817517, 6, 98536, 98757) := by decide +kernel

theorem i91 : Inv 2817537 (204576, 2817517, 6, 98536, 98757) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2785537 202391 2785513 2 97475 97720 (by decide) (by decide) i90
  rw [c91] at h
  exact h

theorem c92 : walk PD 16000 2817537 204576 2817517 6 98536 98757 = (206751, 2849519, 12, 99574, 99815) := by decide +kernel

theorem i92 : Inv 2849537 (206751, 2849519, 12, 99574, 99815) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2817537 204576 2817517 6 98536 98757 (by decide) (by decide) i91
  rw [c92] at h
  exact h

theorem c93 : walk PD 16000 2849537 206751 2849519 12 99574 99815 = (208877, 2881531, 18, 100594, 100848) := by decide +kernel

theorem i93 : Inv 2881537 (208877, 2881531, 18, 100594, 100848) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2849537 206751 2849519 12 99574 99815 (by decide) (by decide) i92
  rw [c93] at h
  exact h

theorem c94 : walk PD 16000 2881537 208877 2881531 18 100594 100848 = (211020, 2913529, 6, 101637, 101886) := by decide +kernel

theorem i94 : Inv 2913537 (211020, 2913529, 6, 101637, 101886) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2881537 208877 2881531 18 100594 100848 (by decide) (by decide) i93
  rw [c94] at h
  exact h

theorem c95 : walk PD 16000 2913537 211020 2913529 6 101637 101886 = (213159, 2945531, 12, 102673, 102913) := by decide +kernel

theorem i95 : Inv 2945537 (213159, 2945531, 12, 102673, 102913) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2913537 211020 2913529 6 101637 101886 (by decide) (by decide) i94
  rw [c95] at h
  exact h

theorem c96 : walk PD 16000 2945537 213159 2945531 12 102673 102913 = (215290, 2977531, 2, 103706, 103943) := by decide +kernel

theorem i96 : Inv 2977537 (215290, 2977531, 2, 103706, 103943) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2945537 213159 2945531 12 102673 102913 (by decide) (by decide) i95
  rw [c96] at h
  exact h

theorem c97 : walk PD 16000 2977537 215290 2977531 2 103706 103943 = (217452, 3009491, 18, 104765, 104992) := by decide +kernel

theorem i97 : Inv 3009537 (217452, 3009491, 18, 104765, 104992) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 2977537 215290 2977531 2 103706 103943 (by decide) (by decide) i96
  rw [c97] at h
  exact h

theorem c98 : walk PD 16000 3009537 217452 3009491 18 104765 104992 = (219568, 3041531, 54, 105810, 105997) := by decide +kernel

theorem i98 : Inv 3041537 (219568, 3041531, 54, 105810, 105997) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3009537 217452 3009491 18 104765 104992 (by decide) (by decide) i97
  rw [c98] at h
  exact h

theorem c99 : walk PD 16000 3041537 219568 3041531 54 105810 105997 = (221694, 3073529, 12, 106849, 107020) := by decide +kernel

theorem i99 : Inv 3073537 (221694, 3073529, 12, 106849, 107020) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3041537 219568 3041531 54 105810 105997 (by decide) (by decide) i98
  rw [c99] at h
  exact h

theorem c100 : walk PD 16000 3073537 221694 3073529 12 106849 107020 = (223862, 3105533, 6, 107887, 108079) := by decide +kernel

theorem i100 : Inv 3105537 (223862, 3105533, 6, 107887, 108079) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3073537 221694 3073529 12 106849 107020 (by decide) (by decide) i99
  rw [c100] at h
  exact h

theorem c101 : walk PD 16000 3105537 223862 3105533 6 107887 108079 = (226006, 3137531, 10, 108925, 109118) := by decide +kernel

theorem i101 : Inv 3137537 (226006, 3137531, 10, 108925, 109118) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3105537 223862 3105533 6 107887 108079 (by decide) (by decide) i100
  rw [c101] at h
  exact h

theorem c102 : walk PD 16000 3137537 226006 3137531 10 108925 109118 = (228147, 3169519, 18, 109965, 110148) := by decide +kernel

theorem i102 : Inv 3169537 (228147, 3169519, 18, 109965, 110148) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3137537 226006 3137531 10 108925 109118 (by decide) (by decide) i101
  rw [c102] at h
  exact h

theorem c103 : walk PD 16000 3169537 228147 3169519 18 109965 110148 = (230320, 3201529, 8, 111029, 111188) := by decide +kernel

theorem i103 : Inv 3201537 (230320, 3201529, 8, 111029, 111188) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3169537 228147 3169519 18 109965 110148 (by decide) (by decide) i102
  rw [c103] at h
  exact h

theorem c104 : walk PD 16000 3201537 230320 3201529 8 111029 111188 = (232480, 3233533, 12, 112067, 112250) := by decide +kernel

theorem i104 : Inv 3233537 (232480, 3233533, 12, 112067, 112250) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3201537 230320 3201529 8 111029 111188 (by decide) (by decide) i103
  rw [c104] at h
  exact h

theorem c105 : walk PD 16000 3233537 232480 3233533 12 112067 112250 = (234608, 3265477, 18, 113094, 113283) := by decide +kernel

theorem i105 : Inv 3265537 (234608, 3265477, 18, 113094, 113283) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3233537 232480 3233533 12 112067 112250 (by decide) (by decide) i104
  rw [c105] at h
  exact h

theorem c106 : walk PD 16000 3265537 234608 3265477 18 113094 113283 = (236753, 3297527, 6, 114141, 114311) := by decide +kernel

theorem i106 : Inv 3297537 (236753, 3297527, 6, 114141, 114311) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3265537 234608 3265477 18 113094 113283 (by decide) (by decide) i105
  rw [c106] at h
  exact h

theorem c107 : walk PD 16000 3297537 236753 3297527 6 114141 114311 = (238873, 3329531, 24, 115167, 115342) := by decide +kernel

theorem i107 : Inv 3329537 (238873, 3329531, 24, 115167, 115342) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3297537 236753 3297527 6 114141 114311 (by decide) (by decide) i106
  rw [c107] at h
  exact h

theorem c108 : walk PD 16000 3329537 238873 3329531 24 115167 115342 = (240961, 3361517, 4, 116189, 116340) := by decide +kernel

theorem i108 : Inv 3361537 (240961, 3361517, 4, 116189, 116340) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3329537 238873 3329531 24 115167 115342 (by decide) (by decide) i107
  rw [c108] at h
  exact h

theorem c109 : walk PD 16000 3361537 240961 3361517 4 116189 116340 = (243105, 3393487, 8, 117217, 117392) := by decide +kernel

theorem i109 : Inv 3393537 (243105, 3393487, 8, 117217, 117392) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3361537 240961 3361517 4 116189 116340 (by decide) (by decide) i108
  rw [c109] at h
  exact h

theorem c110 : walk PD 16000 3393537 243105 3393487 8 117217 117392 = (245255, 3425507, 18, 118254, 118438) := by decide +kernel

theorem i110 : Inv 3425537 (245255, 3425507, 18, 118254, 118438) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3393537 243105 3393487 8 117217 117392 (by decide) (by decide) i109
  rw [c110] at h
  exact h

theorem c111 : walk PD 16000 3425537 245255 3425507 18 118254 118438 = (247403, 3457513, 32, 119314, 119453) := by decide +kernel

theorem i111 : Inv 3457537 (247403, 3457513, 32, 119314, 119453) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3425537 245255 3425507 18 118254 118438 (by decide) (by decide) i110
  rw [c111] at h
  exact h

theorem c112 : walk PD 16000 3457537 247403 3457513 32 119314 119453 = (249452, 3489533, 4, 120317, 120448) := by decide +kernel

theorem i112 : Inv 3489537 (249452, 3489533, 4, 120317, 120448) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3457537 247403 3457513 32 119314 119453 (by decide) (by decide) i111
  rw [c112] at h
  exact h

theorem c113 : walk PD 16000 3489537 249452 3489533 4 120317 120448 = (251564, 3521527, 8, 121334, 121482) := by decide +kernel

theorem i113 : Inv 3521537 (251564, 3521527, 8, 121334, 121482) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3489537 249452 3489533 4 120317 120448 (by decide) (by decide) i112
  rw [c113] at h
  exact h

theorem c114 : walk PD 16000 3521537 251564 3521527 8 121334 121482 = (253643, 3553531, 24, 122348, 122475) := by decide +kernel

theorem i114 : Inv 3553537 (253643, 3553531, 24, 122348, 122475) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3521537 251564 3521527 8 121334 121482 (by decide) (by decide) i113
  rw [c114] at h
  exact h

theorem c115 : walk PD 16000 3553537 253643 3553531 24 122348 122475 = (255760, 3585497, 16, 123403, 123473) := by decide +kernel

theorem i115 : Inv 3585537 (255760, 3585497, 16, 123403, 123473) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3553537 253643 3553531 24 122348 122475 (by decide) (by decide) i114
  rw [c115] at h
  exact h

theorem c116 : walk PD 16000 3585537 255760 3585497 16 123403 123473 = (257928, 3617533, 30, 124478, 124492) := by decide +kernel

theorem i116 : Inv 3617537 (257928, 3617533, 30, 124478, 124492) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3585537 255760 3585497 16 123403 123473 (by decide) (by decide) i115
  rw [c116] at h
  exact h

theorem c117 : walk PD 16000 3617537 257928 3617533 30 124478 124492 = (260036, 3649531, 14, 125490, 125519) := by decide +kernel

theorem i117 : Inv 3649537 (260036, 3649531, 14, 125490, 125519) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 16000 3617537 257928 3617533 30 124478 124492 (by decide) (by decide) i116
  rw [c117] at h
  exact h

theorem c118 : walk PD 8523 3649537 260036 3649531 14 125490 125519 = (261150, 3666581, 42, 126044, 126043) := by decide +kernel

theorem i118 : Inv 3666583 (261150, 3666581, 42, 126044, 126043) := by
  have h := walk_inv PD 1920 3686400 (by decide) PD_test 8523 3649537 260036 3649531 14 125490 125519 (by decide) (by decide) i117
  rw [c118] at h
  exact h

theorem solution : ∃ n > 250000, a n > 0 :=
  final 3666583 261150 3666581 42 126044 126043 i118 (by decide) (by decide)


end FrontierAttempt
