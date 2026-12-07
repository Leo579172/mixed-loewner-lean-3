#!/usr/bin/env python3
"""Regression tests for the dependency boundary, using temporary source copies."""
from pathlib import Path
import shutil
import tempfile
import unittest

import check_dependencies as checker


class DependencyBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='mixed-loewner-audit-test-')
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        shutil.copytree(checker.ROOT / 'MixedLoewner', self.root / 'MixedLoewner')
        shutil.copyfile(checker.ROOT / 'MixedLoewner.lean', self.root / 'MixedLoewner.lean')

    def append(self, module, text):
        path = self.root / 'MixedLoewner' / (module + '.lean')
        with path.open('a', encoding='utf-8') as stream:
            stream.write('\n' + text + '\n')

    def extra(self, name='EscapedProof'):
        path = self.root / 'MixedLoewner' / (name + '.lean')
        path.write_text('def escapedProofData : Nat := 1\n', encoding='utf-8')

    def prepend_import(self, module, dependency):
        path = self.root / 'MixedLoewner' / (module + '.lean')
        text = path.read_text(encoding='utf-8')
        path.write_text(f'import {dependency}\n' + text, encoding='utf-8')

    def test_valid_utf8_sources(self):
        # U+201D contains the byte 0x9d in UTF-8: the reported cp1252 failure.
        self.append('MainDefinitions', '/- UTF-8: “ℂ → ℝ” 中文 -/')
        checker.audit(self.root)

    def test_nested_comments_strings_and_multiple_imports(self):
        source = '''/- import Fake.Outer /- import Fake.Inner -/ -/
import Actual.One Actual.Two -- import Fake.Comment
 def message := "import Fake.String"
'''
        self.assertEqual(checker.imports(source), ['Actual.One', 'Actual.Two'])

    def test_missing_import_rejected(self):
        self.prepend_import('Proofs', 'MixedLoewner.DoesNotExist')
        with self.assertRaisesRegex(ValueError, 'Missing project import'):
            checker.audit(self.root)

    def test_project_cycle_rejected(self):
        self.prepend_import('Proofs', 'MixedLoewner.Proofs')
        with self.assertRaisesRegex(ValueError, 'Project import cycle'):
            checker.audit(self.root)

    def test_entry_point_cycle_rejected(self):
        self.prepend_import('Proofs', 'MixedLoewner')
        with self.assertRaisesRegex(ValueError, 'Project import cycle'):
            checker.audit(self.root)

    def test_statement_boundary_escape_rejected(self):
        self.extra()
        self.prepend_import('MainDefinitions', 'MixedLoewner.EscapedProof')
        with self.assertRaisesRegex(ValueError, 'Unexpected project definition closure'):
            checker.audit(self.root)

    def test_optional_definition_boundary_escape_rejected(self):
        self.extra()
        self.prepend_import('MainPolynomialDefinitions', 'MixedLoewner.EscapedProof')
        with self.assertRaisesRegex(ValueError, 'imports outside the definition boundary'):
            checker.audit(self.root)

    def test_attributed_theorem_in_public_file_rejected(self):
        self.append('MainDefinitions', '@[simp] private theorem injected : True := by trivial')
        with self.assertRaisesRegex(ValueError, 'Unexpected proof/opaque declaration'):
            checker.audit(self.root)

    def test_unused_module_rejected(self):
        self.extra()
        with self.assertRaisesRegex(ValueError, 'Unneeded project source modules'):
            checker.audit(self.root)


if __name__ == '__main__':
    unittest.main(verbosity=2)
