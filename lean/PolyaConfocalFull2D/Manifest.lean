/-!
# PolyaConfocalFull2D.Manifest

Cryptographic SHA-256 digest ledger of the self-contained zero-`libm` C99
certifier suite matching `results/manifest_sha256.json`.
-/

namespace PolyaConfocalFull2D

structure DigestEntry where
  artifact : String
  role     : String
  sha256   : String
  deriving Repr, DecidableEq

def certifierSources : List DigestEntry := [
  ⟨"code/radial_turning_constants_cert.c", "Turning-point radial constant C_tp <= 0.4253", "fd0706fa273f37e1e22faa3a149a84556d055629680e7e0be3d28381b1550369"⟩,
  ⟨"code/radial_dirichlet_constants_cert.c", "Dirichlet radial constant C_D* <= 0.2667", "48b3e6828266c2a19436e633c82ddbd64aa5e429c6098f0495f077056d834d40"⟩,
  ⟨"code/radial_first_zero_cert.c", "Unconditional first-zero floor Phi_1 >= Phi_Ai-0.03", "92c0a9cea904f7af029f176dc03798c66201911fbc6f9364e0d6b0e7170e62bc"⟩,
  ⟨"code/thin_radial_offset_cert.c", "All-mu_1 thin radial offset tau_U <= 0.40 (h<=0.18)", "0f1310b436779bd428b1369584a08da572be1e99a8968d59392df881a18f8c7d"⟩,
  ⟨"code/thin_strip_cert.c", "Global thin strip h <= 0.15350 (all mu_1 >= 0)", "5e369c497f64e154bfe8b1a5b3cff31331a3678b12f5ab134f2c7a03f9efbfed"⟩,
  ⟨"code/outer_low_h_cert.c", "Large-mu_1 M_out(h) on h in [0.03125, 0.25]", "382d8fdaed5e6e7ed542fd968d81f3b395cb320e845e9d3eb36351e9783061b9"⟩,
  ⟨"code/outer_halfplane_cert.c", "Thick half-plane H_out=5.25 and M_out on [0.25,5.25)", "a0dd272c717317cd52932b7e1acf2eab6644d7d5ed517465ad2bcb0b3f4fe21d"⟩,
  ⟨"code/angular_highk_cert.c", "High-k angular Mathieu remainder E_ang <= 1.32", "3b19b3468d7d148df443b8ca49a62390215269db2ec3b34aa7c0fd6328ad6860"⟩,
  ⟨"code/angular_allk_cert.c", "Global all-k angular Mathieu remainder E_ang<=1.32", "ccfcb6aa2558379c2d309e218c5e10a0a4de0213555333bc56646975b33be234"⟩,
  ⟨"code/global_ktail_cert.c", "Global asymptotic tail K_tail <= 340 (1,996 leaves)", "2defd9ebcda259c1d0ba35c7a40b10301b3997f64f7172b36b8dbd985b331ea2"⟩,
  ⟨"code/outer_mu2_closure_cert.c", "Outer compact closure mu_2 >= 2.00 (168.5M cells)", "62a844bdc2acfc139113c1fbeaa45d3bebc5862c8a441dca866955333ce3e6cd"⟩,
  ⟨"code/core_ktail_cert.c", "Core triangle K_tail refinement (721 leaves)", "afee61f9a4da11683891249649cc58390f723bd56f062267fa33514a6862090b"⟩,
  ⟨"code/core_closure_cert.c", "Core triangle closure (154.2M cells) + seam stitch", "cc5a26081093bae4a0e614b474791db5aab749699b06de4109cf524dd6c99d41"⟩,
  ⟨"code/exact_mathieu_crosscheck.c", "Independent exact Mathieu RK4 cross-check (112/112)", "7adfdc24441de78e08233daec1ec1e327b20ce9293f32a06bd00992b58461b70"⟩
]

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

theorem certifierSources_count : certifierSources.length = 14 := by decide

theorem certifierSources_valid_hex :
    certifierSources.all (fun e => isHex64 e.sha256) = true := by decide

end PolyaConfocalFull2D
